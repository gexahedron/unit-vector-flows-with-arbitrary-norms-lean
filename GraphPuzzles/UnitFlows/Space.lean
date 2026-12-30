module

public import GraphPuzzles.UnitFlows.Roots

@[expose] public section

noncomputable section
namespace GraphPuzzles.UnitFlows

/-- Angular offsets, disc coordinate, two horizontal centres, two heights.
The offsets are redundant up to a constant. The chains use at most four
of the five coordinate rays. -/
abbrev X := (Fin 5 → ℝ) × ℂ × ℂ × ℂ × ℝ × ℝ

def turn : X →ₗ[ℝ] X where
  toFun x := (fun i => x.1 (i + 2), ω * x.2.1, (ω^2)⁻¹ * x.2.2.1,
    (ω^2)⁻¹ * x.2.2.2.1, x.2.2.2.2)
  map_add' x y := by simp [mul_add]; rfl
  map_smul' t x := by simp [mul_left_comm]; rfl

def pole (u v : ℝ) : X := (0, 0, 0, 0, u, v)

def apex (n : ℕ) : X :=
  if n ≤ 4 then (fun i => if i = 0 then 1 else 0, 0, 0, 0, 0, 0)
  else if n ≤ 6 then (0, 1, 0, 0, 0, 0)
  else if n ≤ 8 then (0, 0, 1, 0, 0, 0)
  else if n ≤ 10 then (0, 0, 0, 1, 0, 0)
  else 0

def gauge (x : X) : ℝ :=
  max ‖x.2‖ (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 5 =>
    (x.1 i - x.1 (i+1)) / (2 * Real.pi / 5))

end GraphPuzzles.UnitFlows
