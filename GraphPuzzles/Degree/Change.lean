module

public import GraphPuzzles.Degree.Count
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

/-!
# Linear changes of variables for the regular count

Independent linear changes of coordinates in the source and target
carry each zero to its image in the new domain. The chain
rule multiplies the sign at each zero by the two orientation signs.
-/

noncomputable section

namespace BrouwerDegree

variable {n : ℕ} {U : Set (Space n)} {f : Space n → Space n}

private theorem inverse_in_closure (A : Space n ≃L[ℝ] Space n) :
    Set.MapsTo A.symm (closure (A '' U)) (closure U) := by
  rw [← A.image_closure]
  rintro _ ⟨x, hx, rfl⟩
  rwa [A.symm_apply_apply]

theorem Admissible.change (h : Admissible U f) (A B : Space n ≃L[ℝ] Space n) :
    Admissible (A '' U) (fun x => B (f (A.symm x))) where
  isOpen := A.isOpenMap _ h.isOpen
  compact := by rw [← A.image_closure]; exact h.compact.image A.continuous
  cont := B.continuous.comp_continuousOn
    (h.cont.comp A.symm.continuous.continuousOn (inverse_in_closure A))
  free := by
    have hfr : A '' frontier U = frontier (A '' U) := A.toHomeomorph.image_frontier U
    rw [← hfr]
    rintro _ ⟨x, hx, rfl⟩
    rw [A.symm_apply_apply, Ne, B.map_eq_zero_iff]
    exact h.free x hx

/-- Uniform closeness persists under the same change of variables
on the two approximations. No regularity is needed for either map. -/
theorem near_change (U : Set (Space n)) (f : Space n → Space n)
    (A B : Space n ≃L[ℝ] Space n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g, Near U f g δ → Near (A '' U)
      (fun x => B (f (A.symm x))) (fun x => B (g (A.symm x))) ε := by
  obtain ⟨δ, hδ, hm⟩ := Metric.uniformContinuous_iff.mp
    B.toContinuousLinearMap.uniformContinuous ε hε
  exact ⟨δ, hδ, fun _ hg _ hx => hm (hg _ (inverse_in_closure A hx))⟩

private theorem det_mul (u v : Space n →L[ℝ] Space n) :
    (u.comp v).det = u.det * v.det := LinearMap.det_comp _ _

theorem Regular.jac_change (h : Regular U f) (A B : Space n ≃L[ℝ] Space n) (x : Space n) :
    jac (fun y => B (f (A.symm y))) (A x) =
      B.toContinuousLinearMap.det * (jac f x * A.toContinuousLinearMap.det⁻¹) := by
  have hd := h.smooth.differentiable (by simp)
  have hc := (B.hasFDerivAt.comp (A x)
    ((hd (A.symm (A x))).hasFDerivAt.comp (A x) A.symm.hasFDerivAt)).fderiv
  change (fderiv ℝ (B ∘ f ∘ A.symm) (A x)).det = _
  rw [hc, A.symm_apply_apply, det_mul, det_mul, A.det_coe_symm]
  rfl

theorem zeros_change (A B : Space n ≃L[ℝ] Space n) (x : Space n) :
    x ∈ zeros U f ↔ A x ∈ zeros (A '' U) (fun y => B (f (A.symm y))) := by
  have hm : A x ∈ A '' U ↔ x ∈ U := by
    constructor
    · rintro ⟨y, hy, he⟩
      exact A.injective he ▸ hy
    · exact fun hx => ⟨x, hx, rfl⟩
  simp only [zeros, Set.mem_ofPred, hm, A.symm_apply_apply, B.map_eq_zero_iff]

theorem Regular.change (h : Regular U f) (A B : Space n ≃L[ℝ] Space n) :
    Regular (A '' U) (fun x => B (f (A.symm x))) where
  toAdmissible := h.toAdmissible.change A B
  smooth := B.contDiff.comp (h.smooth.comp A.symm.contDiff)
  nonsing := by
    intro y hy
    obtain ⟨x, rfl⟩ := A.surjective y
    rw [h.jac_change]
    exact mul_ne_zero B.toLinearEquiv.isUnit_det'.ne_zero
      (mul_ne_zero (h.nonsing x ((zeros_change A B x).mpr hy))
        (inv_ne_zero A.toLinearEquiv.isUnit_det'.ne_zero))

theorem sgn_mul (a b : ℝ) : sgn (a*b) = sgn a * sgn b := by
  rcases lt_trichotomy 0 a with ha | rfl | ha <;>
    rcases lt_trichotomy 0 b with hb | rfl | hb <;>
    simp_all [sgn, mul_pos_iff, mul_neg_iff]
  grind

theorem sgn_inv (a : ℝ) : sgn a⁻¹ = sgn a := by
  simp only [sgn, inv_lt_zero, inv_pos]

/-- The regular case of the linear change-of-variables formula (D4). -/
theorem Regular.count_change (h : Regular U f) (A B : Space n ≃L[ℝ] Space n) :
    count (A '' U) (fun x => B (f (A.symm x))) =
      sgn A.toContinuousLinearMap.det * sgn B.toContinuousLinearMap.det * count U f := by
  unfold count
  rw [Finset.mul_sum]
  symm
  apply Finset.sum_bijective A A.bijective
  · intro x
    rw [h.mem_zeroSet, (h.change A B).mem_zeroSet]
    exact zeros_change A B x
  · intro x _
    rw [h.jac_change, sgn_mul, sgn_mul, sgn_inv]
    ac_rfl

end BrouwerDegree
