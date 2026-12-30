#!/usr/bin/env bash
# The committed configuration contains only submission fields. Register
# the two independent kernels in a temporary copy for this Linux run.
set -euo pipefail
cd "$(dirname "$0")/.."
command -v bwrap >/dev/null
config=$(mktemp)
trap 'rm -f "$config"' EXIT
prefix=$(lean --print-prefix)
test -x "$prefix/bin/nanoda_bin"
test -x "$prefix/bin/con-ron"
python3 - "$prefix/bin" >"$config" <<'PY'
import json, pathlib, sys
bin_dir = pathlib.Path(sys.argv[1])
config = json.loads(pathlib.Path("comparator.json").read_text())
config["external_kernels"] = {"nanoda": [str(bin_dir / "nanoda_bin")],
                              "con-ron": [str(bin_dir / "con-ron")]}
print(json.dumps(config))
PY
# Only download the transitive closure of the Mathlib imports used here.
mapfile -t imports < <(awk '/^(public )?import Mathlib[.]/ {print $NF}' \
  Challenge.lean Solution.lean VectorFlows.lean VectorFlows/*.lean VectorFlows/*/*.lean | sort -u)
test "${#imports[@]}" -gt 0
lake exe cache get "${imports[@]}"
lake comparator --config "$config"
