module

public import GraphPuzzles.VectorFlows.Incidence
public import GraphPuzzles.VectorFlows.StrictGeometry
public import GraphPuzzles.SixFlow.Tutte
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# From a circle colouring to an integer 3-flow

In Theorems 3.2 and 3.5 the two colours of the unit circle give signed
values modulo three. At a cubic vertex all three outward values have the
same colour. At degree four the colours cancel in antipodal pairs.
-/

namespace GraphPuzzles.VectorFlows

open SixFlow

variable {V E X : Type*} [Fintype V] [Fintype E] [DecidableEq V] [NormedAddCommGroup X]

private theorem cubic_sum {c : X → ZMod 3}
    (hc : ∀ x, ‖x‖ = 1 → c x ≠ 0 ∧ c (-x) = -c x)
    (hadj : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖x - y‖ = 1 → c x = -c y)
    {u v w : X} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hs : u + v + w = 0) : c u + c v + c w = 0 := by
  have huv : c u = c v := by
    have h := hadj u (-v) hu (by rw [norm_neg, hv]) (by
      rw [sub_neg_eq_add, eq_neg_of_add_eq_zero_left hs, norm_neg, hw])
    rwa [(hc v hv).2, neg_neg] at h
  have hvw : c v = c w := by
    have h := hadj v (-w) hv (by rw [norm_neg, hw]) (by
      rw [sub_neg_eq_add, eq_neg_of_add_eq_zero_right (show u + (v + w) = 0 by
        rwa [← add_assoc]), norm_neg, hu])
    rwa [(hc w hw).2, neg_neg] at h
  rw [huv, hvw]
  exact (by decide : ∀ t : ZMod 3, t + t + t = 0) _

/-- Summation over the outward half-edges at a vertex. The last hypothesis
is used only if four half-edges are present. -/
private theorem small_sum {c : X → ZMod 3}
    (hc : ∀ x, ‖x‖ = 1 → c x ≠ 0 ∧ c (-x) = -c x)
    (hadj : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖x - y‖ = 1 → c x = -c y)
    {n : ℕ} (u : Fin n → X) (hu : ∀ i, ‖u i‖ = 1) (hs : ∑ i, u i = 0)
    (hn : n ≤ 4) (h4 : n = 4 → ∀ {a b d e : X},
     ‖a‖ = 1 → ‖b‖ = 1 → ‖d‖ = 1 → ‖e‖ = 1 → a + b + d + e = 0 →
     (b = -a ∧ e = -d) ∨ (d = -a ∧ e = -b) ∨ (d = -b ∧ e = -a)) :
    ∑ i, c (u i) = 0 := by
  interval_cases n
  · simp
  · rw [Fin.sum_univ_one] at hs
    have := hu 0
    simp [hs] at this
  · rw [Fin.sum_univ_two] at hs ⊢
    rw [eq_neg_of_add_eq_zero_right hs, (hc _ (hu 0)).2, add_neg_cancel]
  · rw [Fin.sum_univ_three] at hs ⊢
    exact cubic_sum hc hadj (hu _) (hu _) (hu _) hs
  · rw [Fin.sum_univ_four] at hs ⊢
    rcases h4 rfl (hu _) (hu _) (hu _) (hu _) hs with ⟨hb, he⟩ | ⟨hd, he⟩ | ⟨hd, he⟩
    · rw [hb, he, (hc _ (hu 0)).2, (hc _ (hu 2)).2]
      abel
    · rw [hd, he, (hc _ (hu 0)).2, (hc _ (hu 1)).2]
      abel
    · rw [hd, he, (hc _ (hu 0)).2, (hc _ (hu 1)).2]
      abel

private theorem three_of_colouring (G : LoopMultigraph V E) (hd : ∀ v, G.degree v ≤ 4)
    (hcol : ∃ c : X → ZMod 3, (∀ x, ‖x‖ = 1 → c x ≠ 0 ∧ c (-x) = -c x) ∧
      ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖x - y‖ = 1 → c x = -c y)
    (h4 : ∀ v, G.degree v = 4 → ∀ {a b d e : X},
     ‖a‖ = 1 → ‖b‖ = 1 → ‖d‖ = 1 → ‖e‖ = 1 → a + b + d + e = 0 →
     (b = -a ∧ e = -d) ∨ (d = -a ∧ e = -b) ∨ (d = -b ∧ e = -a))
    (h : HasUnitFlow G X) : HasIntegerFlow G 3 := by
  classical
  obtain ⟨c, hc, hadj⟩ := hcol
  obtain ⟨f, hf, hu⟩ := h
  have hflow : IsFlow G (c ∘ f) := by
    intro v
    let π : Fin (G.degree v) ≃ G.halfEdgesAt v := (Fintype.equivFin _).symm
    let u (i : Fin (G.degree v)) := outward f (π i).val
    have huu (i) : ‖u i‖ = 1 := by
      unfold u outward
      split_ifs <;> simp [hu]
    have hs : ∑ i, u i = 0 := by
      have hh := hf v
      rw [div_eq_sum_outward, ← π.sum_comp] at hh
      exact hh
    rw [div_eq_sum_outward, ← π.sum_comp]
    refine Eq.trans (Finset.sum_congr rfl ?_) (small_sum hc hadj u huu hs (hd v) (h4 v))
    intro i _
    unfold u outward
    split_ifs
    · rfl
    · exact (hc _ (hu _)).2.symm
  obtain ⟨φ, hφ, hmod, hb⟩ := tutte_lift_zmod 3 _ hflow
  refine ⟨φ, hφ, fun e => ⟨abs_pos.mpr ?_, hb e⟩⟩
  intro he
  apply (hc _ (hu e)).1
  change (c ∘ f) e = 0
  rw [← hmod, he, Int.cast_zero]

/-- The non-parallelogram implication of Theorem 3.2, given the circle colouring. -/
theorem three_of_cubic (G : LoopMultigraph V E) (hg : Cubic G) (X : Type*)
    [NormedAddCommGroup X]
    (hcol : ∃ c : X → ZMod 3, (∀ x, ‖x‖ = 1 → c x ≠ 0 ∧ c (-x) = -c x) ∧
      ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖x - y‖ = 1 → c x = -c y)
    (h : HasUnitFlow G X) : HasIntegerFlow G 3 := by
  refine three_of_colouring G (fun v => by rw [hg v]; decide) hcol ?_ h
  intro v hv
  rw [hg v] at hv
  cases hv

/-- The forward implication of Theorem 3.5, given the circle colouring. -/
theorem three_of_strict (G : LoopMultigraph V E) (hd : ∀ v, G.degree v ≤ 4)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hX : Module.finrank ℝ X = 2) (hs : StrictNorm X)
    (hcol : ∃ c : X → ZMod 3, (∀ x, ‖x‖ = 1 → c x ≠ 0 ∧ c (-x) = -c x) ∧
      ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖x - y‖ = 1 → c x = -c y)
    (h : HasUnitFlow G X) : HasIntegerFlow G 3 :=
  three_of_colouring G hd hcol (fun _ _ => strict_four_pairs hX hs) h

end GraphPuzzles.VectorFlows
