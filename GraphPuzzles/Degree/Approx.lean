module

public import GraphPuzzles.Degree.Stability
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.CompactConvergence

@[expose] public section

/-!
# Approximation by maps with regular zeros

Extend a continuous map from the compact domain by Tietze's theorem and
approximate the extension by a smooth map. Sard's lemma in equal dimensions
supplies a small regular value. Subtracting it leaves the derivative
unchanged and makes zero a regular value.
-/

namespace BrouwerDegree

open MeasureTheory Metric
open scoped ContDiff

variable {n m : ℕ} {U : Set (Space n)} {f : Space n → Space n}

/-- Smooth approximation on a compact set. No regularity is needed outside the set. -/
theorem smooth_approx {K : Set (Space n)} {F : Space n → Space m} (hK : IsCompact K)
    (hF : ContinuousOn F K) {ε : ℝ} (he : 0 < ε) :
    ∃ g : Space n → Space m, ContDiff ℝ 2 g ∧ ∀ x ∈ K, dist (F x) (g x) < ε := by
  let F₀ : C(K, Space m) := ⟨K.domRestrict F, continuousOn_iff_continuous_domRestrict.mp hF⟩
  obtain ⟨h, hh⟩ := ContinuousMap.exists_restrict_eq hK.isClosed F₀
  have hd : h ∈ closure {g : C(Space n, Space m) | ContDiff ℝ ∞ g} :=
    ContinuousMap.dense_setOfPred_contDiff h
  rw [mem_closure_iff_nhds_basis
    (nhds_basis_uniformity uniformity_basis_dist.compactConvergenceUniformity)] at hd
  obtain ⟨g, hg, hclose⟩ := hd (K, ε) ⟨hK, he⟩
  change ContDiff ℝ ∞ g at hg
  refine ⟨g, by simpa using contDiff_infty.mp hg 2, fun x hx ↦ ?_⟩
  have heq : h x = F x := DFunLike.congr_fun hh ⟨x, hx⟩
  rw [← heq, dist_comm]
  exact hclose x hx

/-- A differentiable map between coordinate spaces of the same dimension
has a regular value in every open ball about zero. -/
theorem small_regular_value (hf : Differentiable ℝ f) {ε : ℝ} (he : 0 < ε) :
    ∃ y : Space n, ‖y‖ < ε ∧ ∀ x, f x = y → jac f x ≠ 0 := by
  let S := {x | jac f x = 0}
  have hnull : (Measure.addHaar : Measure (Space n)) (f '' S) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero Measure.addHaar
      (f' := fderiv ℝ f) (fun x _ ↦ (hf x).hasFDerivAt.hasFDerivWithinAt)
      (fun _ hx ↦ hx)
  have hn : ¬ball (0 : Space n) ε ⊆ f '' S := by
    intro hs
    exact (measure_ball_pos Measure.addHaar (0 : Space n) he).ne' (measure_mono_null hs hnull)
  obtain ⟨y, hy, hreg⟩ := Set.not_subset.mp hn
  exact ⟨y, by simpa only [mem_ball, dist_zero_right] using hy,
    fun x hx hj ↦ hreg ⟨x, hj, hx⟩⟩

/-- Regular maps approximate every admissible map uniformly on the closure.
Each of the two perturbations uses less than half the boundary gap. -/
theorem Admissible.approx (h : Admissible U f) {ε : ℝ} (he : 0 < ε) :
    ∃ g, Regular U g ∧ Near U f g ε := by
  obtain ⟨δ, hd, hb⟩ := h.gap
  have hr := half_pos (lt_min he hd)
  obtain ⟨p, hp, hclose⟩ := smooth_approx h.compact h.cont hr
  obtain ⟨y, hy, hreg⟩ := small_regular_value (hp.differentiable (by norm_num)) hr
  let g := fun x ↦ p x - y
  have hg : ContDiff ℝ 2 g := hp.sub contDiff_const
  have hn : Near U f g (min ε δ) := by
    intro x hx
    have hdist : dist (p x) (g x) = ‖y‖ := by
      rw [dist_eq_norm, show g x = p x - y from rfl, sub_sub_cancel]
    calc
      dist (f x) (g x) ≤ dist (f x) (p x) + dist (p x) (g x) := dist_triangle _ _ _
      _ < min ε δ / 2 + min ε δ / 2 := add_lt_add (hclose x hx) (hdist.trans_lt hy)
      _ = min ε δ := add_halves _
  have ha := h.of_near hb hg.continuous.continuousOn
    (fun x hx ↦ (hn x hx).trans_le (min_le_right _ _))
  refine ⟨g, ⟨ha, hg, ?_⟩, fun x hx ↦ (hn x hx).trans_le (min_le_left _ _)⟩
  intro x hx
  have heq : p x = y := sub_eq_zero.mp hx.2
  unfold jac g
  rw [fderiv_sub_const]
  exact hreg x heq

end BrouwerDegree
