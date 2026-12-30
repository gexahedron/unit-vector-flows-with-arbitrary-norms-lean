module

public import GraphPuzzles.Degree.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# The pullback of a volume form

A smooth homotopy pulls back the weighted volume form on real n-space
to a closed n-form on real (n+1)-space. Its signed coefficients have
zero divergence. On each slice of constant time, the first coefficient
is the signed Jacobian multiplied by the weight at the image point.
-/

noncomputable section

namespace BrouwerDegree

variable {n : ℕ}

/-- The standard volume form evaluated on the ordered coordinate vectors is one. -/
private def volumeForm (n : ℕ) : Space n [⋀^Fin n]→L[ℝ] ℝ :=
  { (Pi.basisFun ℝ (Fin n)).det with
    cont := by
      change Continuous (fun v : Fin n → Space n => (Pi.basisFun ℝ (Fin n)).det v)
      simp_rw [Pi.basisFun_det_apply]
      exact Continuous.matrix_det (A := fun v : Fin n → Space n => Matrix.of v) continuous_id }

private theorem volumeForm_linear (L : Space n →L[ℝ] Space n) :
    volumeForm n (L ∘ Pi.basisFun ℝ (Fin n)) = L.det := by
  change (Pi.basisFun ℝ (Fin n)).det (L.toLinearMap ∘ Pi.basisFun ℝ (Fin n)) = L.det
  rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]

/-- An alternating (n+1)-form on real n-space vanishes. -/
private theorem top_closed (ω : Space n → Space n [⋀^Fin n]→L[ℝ] ℝ) (x : Space n) :
    extDeriv ω x = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  apply (extDeriv ω x).toAlternatingMap.map_linearDependent v
  intro hv
  have h := hv.fintype_card_le_finrank
  simp [Space] at h

private def sliceLinear (n : ℕ) : Space n →L[ℝ] Space (n+1) :=
  ContinuousLinearMap.finCons (M := fun _ : Fin (n+1) => ℝ) 0 (ContinuousLinearMap.id ℝ _)

private theorem slice_basis (i : Fin n) :
    sliceLinear n (Pi.basisFun ℝ (Fin n) i) = Pi.single i.succ 1 := by
  rw [Pi.basisFun_apply]
  change Fin.cons (α := fun _ : Fin (n+1) => ℝ) 0 (Pi.single i 1) = _
  funext j
  cases j using Fin.cases <;> simp [Pi.single_apply]

private theorem slice_deriv {F : Space (n+1) → Space n} (hF : Differentiable ℝ F)
    (t : ℝ) (x : Space n) :
    fderiv ℝ F (Fin.cons t x) ∘
      (0 : Fin (n+1)).removeNth (fun i => (Pi.single i 1 : Space (n+1))) =
      fderiv ℝ (fun y : Space n => F (Fin.cons t y)) x ∘ Pi.basisFun ℝ (Fin n) := by
  have hl : HasFDerivAt (fun y : Space n => Fin.cons t y : Space n → Space (n+1))
      (sliceLinear n) x :=
    HasFDerivAt.finCons (F' := fun _ : Fin (n+1) => ℝ)
      (hasFDerivAt_const t x) (hasFDerivAt_id x)
  have hc := (hF (Fin.cons t x)).hasFDerivAt.comp x hl
  change _ = fderiv ℝ (F ∘ fun y : Space n => Fin.cons t y) x ∘ Pi.basisFun ℝ (Fin n)
  rw [hc.fderiv]
  funext i
  rw [Fin.removeNth_zero]
  exact congrArg (fderiv ℝ F (Fin.cons t x)) (slice_basis i).symm

/-- Pulling back the weighted volume form gives a divergence-free field
whose time component is the weighted Jacobian of the spatial map. -/
theorem pullback {F : Space (n+1) → Space n} {b : Space n → ℝ}
    (hF : ContDiff ℝ 2 F) (hb : ContDiff ℝ 1 b) :
    ∃ H : Fin (n+1) → Space (n+1) → ℝ,
      (∀ i, Differentiable ℝ (H i)) ∧
      (∀ x, ∑ i, fderiv ℝ (H i) x (Pi.single i 1) = 0) ∧
      (∀ i x, b (F x) = 0 → H i x = 0) ∧
      ∀ (t : ℝ) (x : Space n), H 0 (Fin.cons t x) =
        jac (fun y : Space n => F (Fin.cons t y)) x * b (F (Fin.cons t x)) := by
  let ω := fun y => b y • volumeForm n
  let β := fun x => (ω (F x)).compContinuousLinearMap (fderiv ℝ F x)
  let v : Fin (n+1) → Space (n+1) := fun i => Pi.single i 1
  let H := fun (i : Fin (n+1)) x => (-1 : ℤ) ^ i.val • β x (i.removeNth v)
  have hω : Differentiable ℝ ω := hb.differentiable_one.smul (differentiable_const _)
  have h₁ : Differentiable ℝ F := hF.differentiable (by simp)
  have h₂ : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (le_refl 2)).differentiable_one
  have hβ : Differentiable ℝ β := fun x =>
    ((hω (F x)).comp x (h₁ x)).continuousAlternatingMapCompContinuousLinearMap (h₂ x)
  have hd (i : Fin (n+1)) := hβ.continuousAlternatingMap_apply_const (i.removeNth v)
  refine ⟨H, fun i => (hd i).const_smul ((-1 : ℤ) ^ i.val), ?_, ?_, ?_⟩
  · intro x
    have hc : extDeriv β x v = 0 := by
      unfold β
      rw [extDeriv_pullback (hω (F x)) hF.contDiffAt (by simp), top_closed]
      rfl
    rw [← hc, extDeriv_apply (hβ x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold H
    rw [fderiv_fun_const_smul (hd i x)]
    rfl
  · intro i x hx
    simp [H, β, ω, hx]
  · intro t x
    simp only [H, β, ω, Fin.val_zero, pow_zero, one_smul,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      smul_apply, smul_eq_mul]
    unfold v
    rw [slice_deriv h₁, volumeForm_linear, mul_comm]
    rfl

end BrouwerDegree
