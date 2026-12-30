"""Check the submission layout before compilation. Run at the repository root."""
import json
from pathlib import Path
import re

config = json.loads(Path("comparator.json").read_text())
names = config["theorem_names"]
assert names and len(names) == len(set(names))
assert sorted(config["permitted_axioms"]) == ["Classical.choice", "Quot.sound", "propext"]
assert config["challenge_module"] == "Challenge" and config["solution_module"] == "Solution"
assert set(config) == {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
assert Path("lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.1"
for dep in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    assert dep["type"] == "git" and re.fullmatch("[0-9a-f]{40}", dep["rev"]), dep["name"]

for path in Path(".").rglob("*.lean"):
    if set(path.parts) & {".lake", ".git"}:
        continue
    assert not path.is_symlink(), path
    body = path.read_text()
    assert body.startswith("module\n") and len(body.splitlines()) <= 10000, path
    if path == Path("Challenge.lean"):
        assert len(body.splitlines()) <= 1000 and len(body.encode()) <= 102400
        imports = re.findall(r"^(?:public )?import (\S+)", body, re.M)
        assert imports and all(x.startswith("Mathlib.") for x in imports)
        assert len(re.findall(r"^  sorry$", body, re.M)) == len(names)
    else:
        assert not re.search(r"\b(sorry|sorryAx|admit|native_decide|axiom|ofReduceBool)\b", body), path

for path in ("Challenge.lean", "Solution.lean"):
    body = Path(path).read_text()
    assert "namespace GraphPuzzles.VectorFlows.Palomar\n" in body
    assert ["GraphPuzzles.VectorFlows.Palomar." + n for n in
            re.findall(r"^theorem (\w+)", body, re.M)] == names
assert re.findall(r"^#print axioms (\S+)", Path("checks/Axioms.lean").read_text(), re.M) == names
print(f"Verified the source layout and {len(names)} comparison targets")

# Keep the independent challenge and the solution's flow definitions aligned.
model = Path("GraphPuzzles/Graph/FlowModel.lean").read_text()
definitions = model[model.index("/-- The ends of every edge"):].strip()
assert definitions in Path("Challenge.lean").read_text()
