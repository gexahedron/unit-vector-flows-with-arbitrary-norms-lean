module

public import GraphPuzzles.UnitFlows.Chains
public import GraphPuzzles.UnitFlows.Gauge
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-! # A uniform lower bound on the gauge of the first ten families of cones -/

namespace GraphPuzzles.UnitFlows

theorem collar {a b c d : X}
    (hpos : ∀ n : ℕ, n ≤ 10 → ∀ l, Chains.Support turn apex a b c d n l →
      ∀ x ∈ convexHull ℝ {y | y ∈ apex n :: l}, 0 < gauge x) :
    ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ 1 ∧ ∀ n : ℕ, n ≤ 10 →
      ∀ l, Chains.Support turn apex a b c d n l →
        ∀ x ∈ convexHull ℝ {y | y ∈ apex n :: l}, 2 * ε ≤ gauge x := by
  let S := ⋃ n ∈ {n : ℕ | n ≤ 10}, ⋃ l ∈ {l | Chains.Support turn apex a b c d n l},
    convexHull ℝ {y | y ∈ apex n :: l}
  have hc : IsCompact S :=
    (Set.finite_le_nat _).isCompact_biUnion fun n _ ↦
      (Chains.Support.finite turn apex a b c d n).isCompact_biUnion fun l _ ↦
        (apex n :: l).finite_toSet.isCompact_convexHull ℝ
  -- Including 1 in the set of values gives the required upper bound.
  obtain ⟨r, hr, hmin⟩ := ((hc.image continuous_gauge).insert 1).exists_isMinOn
    ⟨1, Set.mem_insert _ _⟩ continuous_id.continuousOn
  have hr0 : 0 < r := by
    rcases hr with rfl | ⟨x, hx, rfl⟩
    · exact zero_lt_one
    obtain ⟨n, hn, hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨l, hl, hx⟩ := Set.mem_iUnion₂.mp hx
    exact hpos n hn l hl x hx
  refine ⟨r / 2, half_pos hr0, ?_⟩
  rw [mul_div_cancel₀ _ two_ne_zero]
  refine ⟨hmin (Set.mem_insert _ _), fun n hn l hl x hx ↦ ?_⟩
  exact hmin (Or.inr ⟨x, Set.mem_iUnion₂.mpr ⟨n, hn,
    Set.mem_iUnion₂.mpr ⟨l, hl, hx⟩⟩, rfl⟩)

end GraphPuzzles.UnitFlows
