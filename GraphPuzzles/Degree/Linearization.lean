module

public import GraphPuzzles.Degree.Count
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.DiscreteSubset
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Local degree at a differentiable zero

Only the derivative at the specified zero is needed. Its inverse gives
a linear lower bound which dominates the remainder on a small punctured
ball, uniformly throughout the straight-line homotopy.
-/

namespace BrouwerDegree

open scoped Topology Classical
open Metric

variable {n : ℕ} {U : Set (Space n)} {f : Space n → Space n} {x : Space n}

private theorem nonsing_deriv (hn : jac f x ≠ 0) : HasFDerivAt f (fderiv ℝ f x) x := by
  apply DifferentiableAt.hasFDerivAt
  by_contra hd
  have hi : Function.Injective (fderiv ℝ f x) :=
    ((fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero hn).injective
  have he : f = fun _ => 0 := by
    funext y
    apply hi
    rw [fderiv_zero_of_not_differentiableAt hd]
    rfl
  exact hd (by rw [he]; fun_prop)

private theorem tangent_lower (D : Space n →L[ℝ] Space n) (hn : D.det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ≠ 0, c * ‖z‖ < ‖D z‖ := by
  let L := D.toContinuousLinearEquivOfDetNeZero hn
  let B := L.symm.toContinuousLinearMap
  have hp : 0 < ‖B‖ + 1 := by positivity
  refine ⟨(‖B‖ + 1)⁻¹, inv_pos.mpr hp, ?_⟩
  intro z hz
  have hb : ‖z‖ ≤ ‖B‖ * ‖L z‖ := by
    have := B.le_opNorm (L z)
    rwa [show B (L z) = z from L.symm_apply_apply z] at this
  have hnz : 0 < ‖L z‖ := norm_pos_iff.mpr (fun he => hz (L.injective (he.trans (map_zero L).symm)))
  rw [inv_mul_lt_iff₀ hp, add_mul, one_mul]
  exact hb.trans_lt (lt_add_of_pos_right _ hnz)

/-- The straight segment from the given map to the tangent map at its zero. -/
noncomputable def tangentHomotopy (f : Space n → Space n) (x : Space n)
    (t : ℝ) (y : Space n) : Space n :=
  fderiv ℝ f x (y - x) + (1 - t) • (f y - fderiv ℝ f x (y - x))

theorem tangentHomotopy_zero (f : Space n → Space n) (x : Space n) :
    tangentHomotopy f x 0 = f := by
  funext y
  simp [tangentHomotopy]

theorem tangentHomotopy_one (f : Space n → Space n) (x : Space n) :
    tangentHomotopy f x 1 = fun y => fderiv ℝ f x (y - x) := by
  funext y
  simp [tangentHomotopy]

private theorem tangent_no_zero (hx : f x = 0) (hn : jac f x ≠ 0) :
    ∀ᶠ y in 𝓝 x, y ≠ x → ∀ t ∈ Set.Icc (0 : ℝ) 1, tangentHomotopy f x t y ≠ 0 := by
  obtain ⟨c, hc, hl⟩ := tangent_lower (fderiv ℝ f x) hn
  filter_upwards [(nonsing_deriv hn).isLittleO.def hc] with y hy
  intro hyx t ht hz
  rw [hx, sub_zero] at hy
  have ht' : ‖1 - t‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact sub_le_self _ ht.1
  apply (hl (y - x) (sub_ne_zero.mpr hyx)).not_ge
  unfold tangentHomotopy at hz
  calc
    ‖fderiv ℝ f x (y - x)‖ = ‖-((1 - t) • (f y - fderiv ℝ f x (y - x)))‖ :=
      congrArg norm (add_eq_zero_iff_eq_neg.mp hz)
    _ = ‖1 - t‖ * ‖f y - fderiv ℝ f x (y - x)‖ := by rw [norm_neg, norm_smul]
    _ ≤ ‖f y - fderiv ℝ f x (y - x)‖ := mul_le_of_le_one_left (norm_nonneg _) ht'
    _ ≤ c * ‖y - x‖ := hy

/-- Finiteness also holds with no smoothness assumption away from the zeros. -/
theorem Admissible.finite_of_nonsing (h : Admissible U f)
    (hn : ∀ x ∈ zeros U f, jac f x ≠ 0) : (zeros U f).Finite := by
  refine h.compact_zeros.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_)
  intro x hx
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (tangent_no_zero hx.2 (hn x hx))
  refine ⟨ball x ε, isOpen_ball, Set.Subset.antisymm ?_
    (Set.singleton_subset_iff.mpr ⟨mem_ball_self hε, hx⟩)⟩
  intro y hy
  apply Set.mem_singleton_iff.mpr
  by_contra hyx
  have hy0 := hb hy.1 hyx 0 (Set.left_mem_Icc.mpr zero_le_one)
  rw [tangentHomotopy_zero] at hy0
  exact hy0 hy.2.2

private theorem tangent_count {D : Space n →L[ℝ] Space n} (hn : D.det ≠ 0)
    (hx : x ∈ U) (ha : Admissible U (fun y => D (y - x))) :
    Regular U (fun y => D (y - x)) ∧ count U (fun y => D (y - x)) = sgn D.det := by
  let g := fun y => D (y - x)
  have hj (y) : jac g y = D.det := by
    have hD : HasFDerivAt g D y := by
      simpa [g, Function.comp_def] using D.hasFDerivAt.comp y (hasFDerivAt_sub_const x)
    rw [jac, hD.fderiv]
  have hr : Regular U g :=
    ⟨ha, D.contDiff.comp (contDiff_id.sub contDiff_const), fun y _ => (hj y).trans_ne hn⟩
  have hi : Function.Injective D := (D.toContinuousLinearEquivOfDetNeZero hn).injective
  have hs : zeroSet U g = {x} := by
    ext y
    rw [hr.mem_zeroSet, Finset.mem_singleton]
    constructor
    · intro hy
      exact sub_eq_zero.mp (hi (hy.2.trans (map_zero D).symm))
    · rintro rfl
      exact ⟨hx, by simp [g]⟩
  refine ⟨hr, ?_⟩
  change count U g = _
  rw [count, hs, Finset.sum_singleton, hj]

/-- Every sufficiently small ball has an admissible straight-line homotopy
to the tangent map. The latter has a single zero with the prescribed sign. -/
theorem Admissible.linearization (h : Admissible U f) {x : Space n}
    (hx : x ∈ zeros U f) (hn : jac f x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
      ∃ H : ℝ → Space n → Space n, H 0 = f ∧
        ContinuousOn (Function.uncurry H) (Set.Icc (0 : ℝ) 1 ×ˢ closure (ball x r)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, Admissible (ball x r) (H t)) ∧
        Regular (ball x r) (H 1) ∧ count (ball x r) (H 1) = sgn (jac f x) := by
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (h.isOpen.mem_nhds hx.1) (tangent_no_zero hx.2 hn))
  refine ⟨ε, he, ?_⟩
  intro r hr hrε
  have hs : closure (ball x r) ⊆ ball x ε :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball hrε)
  let S := Set.Icc (0 : ℝ) 1 ×ˢ closure (ball x r)
  have hc : ContinuousOn (Function.uncurry (tangentHomotopy f x)) S := by
    have hf : ContinuousOn (fun p : ℝ × Space n => f p.2) S :=
      h.cont.comp continuous_snd.continuousOn (fun _ hp => subset_closure (hb (hs hp.2)).1)
    have hD : ContinuousOn (fun p : ℝ × Space n => fderiv ℝ f x (p.2 - x)) S :=
      ((fderiv ℝ f x).continuous.comp (continuous_snd.sub continuous_const)).continuousOn
    have ht : Continuous (fun p : ℝ × Space n => 1 - p.1) := continuous_const.sub continuous_fst
    exact hD.add (ht.continuousOn.smul (hf.sub hD))
  have ha (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Admissible (ball x r) (tangentHomotopy f x t) := by
    refine ⟨isOpen_ball, (isCompact_closedBall x r).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall, hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨ht, hy⟩), ?_⟩
    intro y hy
    rw [isOpen_ball.frontier_eq] at hy
    exact (hb (hs hy.1)).2 (fun heq => hy.2 (heq.symm ▸ mem_ball_self hr)) t ht
  refine ⟨tangentHomotopy f x, tangentHomotopy_zero _ _, hc, ha, ?_⟩
  have ha1 := ha 1 (Set.right_mem_Icc.mpr zero_le_one)
  rw [tangentHomotopy_one] at ha1 ⊢
  exact tangent_count (D := fderiv ℝ f x) hn (mem_ball_self hr) ha1

end BrouwerDegree
