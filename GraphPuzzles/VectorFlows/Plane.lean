module

public import GraphPuzzles.VectorFlows.Brass
public import GraphPuzzles.VectorFlows.Cheby
public import GraphPuzzles.VectorFlows.Cubic
public import GraphPuzzles.VectorFlows.Span
public import GraphPuzzles.VectorFlows.Strict
public import GraphPuzzles.VectorFlows.Uniform

@[expose] public section

/-!
# Unit flows in normed planes

Theorem 3.2 separates the two shapes of a planar unit ball. In the
non-parallelogram case, use the two-colouring of the unit circle.
For the parallelogram case see `square_iff`. The two cases give the
dimension bound in Corollary 3.4. Under strict convexity the same
two-colouring also applies at vertices of degree four.
-/

namespace GraphPuzzles.VectorFlows

open SixFlow

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Theorem 3.2(i). In a plane whose unit ball is not a parallelogram,
the cubic graphs admitting unit flows are exactly the bipartite ones. -/
theorem nonsquare_iff (G : LoopMultigraph V E) (hg : Cubic G)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hX : Module.finrank ℝ X = 2) (hn : ¬ SquarePlane X) :
    (HasUnitFlow G X ↔ Bipartite G) ∧ (Bipartite G ↔ HasIntegerFlow G 3) := by
  have hb := bipartite_iff_three G hg
  refine ⟨⟨fun h => hb.mpr ?_, fun h => proposition_3_1 G (hb.mp h) X hX.ge⟩, hb⟩
  exact three_of_cubic G hg X (circle_colouring X hX hn) h

/-- A bipartite cubic graph admits a unit flow in the maximum-norm plane.
Theorem 3.2(ii) then supplies a three-edge-colouring. -/
theorem colourable_of_bipartite (G : LoopMultigraph V E) (hg : Cubic G)
    (hb : Bipartite G) : ThreeEdgeColourable G := by
  have hd : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  have hs : SquarePlane (ℝ × ℝ) := by
    refine ⟨(1, 0), (0, 1), fun a b => ?_⟩
    simp [Prod.norm_def, Real.norm_eq_abs]
  exact (square_iff G hg (ℝ × ℝ) hd hs).mp
    (proposition_3_1 G ((bipartite_iff_three G hg).mp hb) (ℝ × ℝ) hd.ge)

/-- Corollary 3.4. If a cubic graph has no three-edge-colouring, the
values of any unit flow span at least three dimensions. -/
theorem span_ge_three (G : LoopMultigraph V E) (hg : Cubic G)
    (hc : ¬ ThreeEdgeColourable G) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : E → X) (hf : IsFlow G f) (hu : ∀ e, ‖f e‖ = 1) :
    3 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range f)) := by
  refine span_ge_three_of_plane ?_ hg hc f hf hu
  intro Y _ _ _ hd h
  by_cases hs : SquarePlane Y
  · exact (square_iff G hg Y hd hs).mp h
  · exact colourable_of_bipartite G hg ((nonsquare_iff G hg Y hd hs).1.mp h)

/-- Theorem 3.5. In a strictly convex normed plane and for maximum degree
at most four, unit flows and nowhere-zero integer 3-flows are equivalent. -/
theorem strict_iff (G : LoopMultigraph V E) (hd : ∀ v, G.degree v ≤ 4)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hX : Module.finrank ℝ X = 2) (hs : StrictNorm X) :
    HasUnitFlow G X ↔ HasIntegerFlow G 3 :=
  ⟨three_of_strict G hd X hX hs (circle_colouring X hX (strict_not_square hs)),
   fun h => proposition_3_1 G h X hX.ge⟩

end GraphPuzzles.VectorFlows
