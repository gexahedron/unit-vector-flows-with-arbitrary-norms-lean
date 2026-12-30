module

public import GraphPuzzles.VectorFlows.Incidence
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The dimension of a cubic unit flow

At a cubic vertex the three outward values sum to zero. Two of them
are linearly independent since three signed unit vectors on a line
cannot sum to zero. If all edge values span a plane, the classification
in Theorem 3.2 applies in that plane with its induced norm.
-/

namespace GraphPuzzles.VectorFlows

open SixFlow

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable {G : LoopMultigraph V E}

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem rank_of_three [FiniteDimensional ℝ X] {x y z : X}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hs : x + y + z = 0) : 2 ≤ Module.finrank ℝ X := by
  have hn : ‖x + y‖ = 1 := by rw [eq_neg_of_add_eq_zero_left hs, norm_neg, hz]
  have hi : LinearIndependent ℝ ![x, y] := by
    refine linearIndependent_fin2.mpr ⟨norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero), ?_⟩
    intro a
    change a • y ≠ x
    intro h
    rw [← h, norm_smul, Real.norm_eq_abs, hy, mul_one] at hx
    rw [← h, show a • y + y = (a + 1) • y by rw [add_smul, one_smul], norm_smul, Real.norm_eq_abs,
        hy, mul_one] at hn
    rcases eq_or_eq_neg_of_abs_eq hx with rfl | rfl <;> norm_num at hn
  simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank

private theorem rank_of_cubic_flow [FiniteDimensional ℝ X]
    (hG : Cubic G) (v : V) (h : HasUnitFlow G X) : 2 ≤ Module.finrank ℝ X := by
  obtain ⟨f, hf, hu⟩ := h
  let e : Fin 3 ≃ G.halfEdgesAt v := (Fintype.equivFinOfCardEq (hG v)).symm
  let g (i : Fin 3) := outward f (e i).val
  have hg (i : Fin 3) : ‖g i‖ = 1 := by
    unfold g outward
    split_ifs <;> simp [hu]
  have hs : ∑ i, g i = 0 :=
    (e.sum_comp (fun j ↦ outward f j.val)).trans ((div_eq_sum_outward G f v).symm.trans (hf v))
  rw [Fin.sum_univ_three] at hs
  exact rank_of_three (hg 0) (hg 1) (hg 2) hs

/-- Corollary 3.4 deduced from the planar implication in Theorem 3.2.
Only the span of the given flow needs to be finite-dimensional. -/
theorem span_ge_three_of_plane
    (plane : ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y],
      Module.finrank ℝ Y = 2 → HasUnitFlow G Y → ThreeEdgeColourable G)
    (hG : Cubic G) (hc : ¬ ThreeEdgeColourable G)
    (f : E → X) (hf : IsFlow G f) (hu : ∀ e, ‖f e‖ = 1) :
    3 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range f)) := by
  let H := Submodule.span ℝ (Set.range f)
  have : FiniteDimensional ℝ H := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let g : E → H := fun e ↦ ⟨f e, Submodule.subset_span (Set.mem_range_self e)⟩
  have hg : IsFlow G g := by
    intro v
    apply Subtype.ext
    exact (div_map (G := G) H.subtype.toAddMonoidHom g v).symm.trans (hf v)
  have h : HasUnitFlow G H := ⟨g, hg, hu⟩
  obtain ⟨v⟩ : Nonempty V := by
    by_contra hn
    exact hc ⟨fun _ ↦ 0, fun v ↦ (hn ⟨v⟩).elim⟩
  have hlo := rank_of_cubic_flow hG v h
  have hne : Module.finrank ℝ H ≠ 2 := fun hd ↦ hc (plane H hd h)
  change 3 ≤ Module.finrank ℝ H
  omega

end GraphPuzzles.VectorFlows
