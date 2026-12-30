module

public import GraphPuzzles.UnitFlows.Roots

@[expose] public section

noncomputable section

namespace GraphPuzzles.UnitFlows

/-- Closure error of the spokes and two lists of length errors. -/
abbrev Y := ℂ × (Fin 5 → ℝ) × (Fin 5 → ℝ)

/-- Relabelling by two steps and changing the horizontal frame. -/
def turnY (y : Y) : Y :=
  ((ω ^ 2)⁻¹ * y.1, fun i => y.2.1 (i + 2), fun i => y.2.2 (i + 2))

/-- Signed means (first bit selects α or β, second bit selects the positive
or negative sign), then three free orbits of five labels. -/
abbrev Label := (Bool × Bool) ⊕ (Fin 3 × Fin 5)

end GraphPuzzles.UnitFlows
