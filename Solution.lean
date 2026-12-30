module

public import GraphPuzzles

@[expose] public section

namespace GraphPuzzles.VectorFlows.Palomar

open SixFlow
open scoped ENat Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : LoopMultigraph V E)

/-- Theorem 2.1. A flow in the closed annulus of radii one and two. -/
theorem theorem_2_1 (hG : G.IsBridgeless)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : 2 ≤ Module.finrank ℝ X) :
    ∃ f : E → X, IsFlow G f ∧ ∀ e, 1 ≤ ‖f e‖ ∧ ‖f e‖ ≤ 2 := by
  exact VectorFlows.theorem_2_1 G hG X hX

/-- Proposition 3.1. A nowhere-zero integer three-flow gives a unit flow. -/
theorem proposition_3_1 (hG : HasIntegerFlow G 3)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : 2 ≤ Module.finrank ℝ X) :
    HasUnitFlow G X := by
  exact VectorFlows.proposition_3_1 G hG X hX

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Theorem 3.2. The two alternatives for cubic graphs in a normed plane. -/
theorem theorem_3_2 [FiniteDimensional ℝ X] (hg : Cubic G) (hX : Module.finrank ℝ X = 2) :
    (¬ SquarePlane X → (HasUnitFlow G X ↔ Bipartite G) ∧ (Bipartite G ↔ HasIntegerFlow G 3)) ∧
    (SquarePlane X → (HasUnitFlow G X ↔ ThreeEdgeColourable G)) := by
  exact ⟨nonsquare_iff G hg X hX, square_iff G hg X hX⟩

/-- Corollary 3.4. Every unit flow on an uncolourable cubic graph spans at least three dimensions. -/
theorem corollary_3_4 (hg : Cubic G) (hc : ¬ ThreeEdgeColourable G)
    (f : E → X) (hf : IsFlow G f) (hu : ∀ e, ‖f e‖ = 1) :
    3 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range f)) := by
  exact span_ge_three G hg hc f hf hu

/-- Theorem 3.5. The criterion for maximum degree four in a strictly convex plane. -/
theorem theorem_3_5 [FiniteDimensional ℝ X] (hd : ∀ v, G.degree v ≤ 4)
    (hX : Module.finrank ℝ X = 2) (hs : StrictNorm X) :
    HasUnitFlow G X ↔ HasIntegerFlow G 3 := by
  exact strict_iff G hd X hX hs

/-- Corollary 3.6. A simple plane graph on ten vertices with circular flow number
seven halves and no unit flow in a strictly convex normed plane. -/
theorem corollary_3_6 :
    IsSimpleGraph counterGraph ∧ HasPlaneDrawing counterGraph ∧
    (∀ v, counterGraph.degree v ≤ 4) ∧ IsLeast {r | HasCircularFlow counterGraph r} (7/2) ∧
    ∀ (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y],
      Module.finrank ℝ Y = 2 → StrictNorm Y → ¬ HasUnitFlow counterGraph Y := by
  refine ⟨counter_simple, counter_planar, counter_degree, counter_circular, ?_⟩
  intro Y _ _ _ hy hs h
  exact counter_no_three ((strict_iff counterGraph counter_degree Y hy hs).mp h)

open scoped ENNReal in
/-- Corollary 3.6 for ℓᵖ. For each finite p greater than one there is a positive gap above two. -/
theorem corollary_3_6_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hfin : p < ∞) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (r : ℝ) (f : Fin 17 → PiLp p (fun _ : Fin 2 => ℝ)),
      IsFlow counterGraph f → (∀ e, 1 ≤ ‖f e‖ ∧ ‖f e‖ ≤ r - 1) → 2 + ε ≤ r := by
  exact piLp_gap corollary_3_6.2.2.2.2 p hp hfin

/-- Theorem 4.3. Testing a set on the complete graph of order four suffices.
The minimum counts vectors individually, including both signs. -/
theorem theorem_4_3 [FiniteDimensional ℝ X] (hX : 3 ≤ Module.finrank ℝ X) :
    (∀ S : Set X, UnitSet S → (Universal S ↔ HasSetFlow k4 S) ∧
      (HasSetFlow k4 S ↔ ∃ p : Fin 4 → X, Equilateral p ∧ Differences p ⊆ S)) ∧
    IsLeast {n : ℕ∞ | ∃ S : Set X, UnitSet S ∧ Universal S ∧ S.encard = n}
      (if SquarePlane X then 8 else 12) := by
  exact ⟨fun _ hS => four_equivalence hS, minimum_palette (petty X hX)⟩

/-- Corollary 4.4. This covers all graphs with a nowhere-zero integer four-flow
and, in particular, all three-edge-colourable cubic graphs. -/
theorem corollary_4_4 [FiniteDimensional ℝ X] (hX : 3 ≤ Module.finrank ℝ X) :
    (HasIntegerFlow G 4 → HasUnitFlow G X) ∧
    (Cubic G → ThreeEdgeColourable G → HasUnitFlow G X) := by
  obtain ⟨_, hp⟩ := petty X hX
  exact ⟨fun h => unit_of_four h hp, fun hg hc => unit_of_four (four_of_colouring G hg hc) hp⟩

/-- Theorem 5.1. A, B and C give the values on vⱼ → vⱼ₊₁, wⱼ → wⱼ₊₂ and
vⱼ → wⱼ. The two equations are conservation at vⱼ and wⱼ respectively.
Only the supplied norm N measures lengths. -/
theorem theorem_5_1 (N : Seminorm ℝ (EuclideanSpace ℝ (Fin 3)))
    (hN : ∀ x, x ≠ 0 → 0 < N x) :
    ∃ A B C : Fin 5 → EuclideanSpace ℝ (Fin 3),
      (∀ j, N (A j) = 1 ∧ N (B j) = 1 ∧ N (C j) = 1 ∧
        A (j - 1) - A j = C j ∧ B j - B (j - 2) = C j) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range C)) = 2 := by
  exact petersen_spokes N hN

end GraphPuzzles.VectorFlows.Palomar
