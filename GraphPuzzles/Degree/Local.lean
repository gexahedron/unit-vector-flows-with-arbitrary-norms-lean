module

public import GraphPuzzles.Degree.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-!
# Local contribution of a regular zero

The inverse function theorem supplies a neighbourhood on which the map is
injective. Shrink the neighbourhood until the Jacobian has constant sign.
The change of variables formula then evaluates the integral for every
test function supported sufficiently close to zero.
-/

namespace BrouwerDegree

open MeasureTheory Filter
open scoped Topology

variable {n : ℕ} {U : Set (Space n)} {f : Space n → Space n} {x : Space n}

/-- Near a regular zero the Jacobian is its absolute value multiplied
by the sign at the zero. -/
private theorem Regular.jac_sign_near (h : Regular U f) (hx : x ∈ zeros U f) :
    ∀ᶠ z in 𝓝 x, jac f z = (sgn (jac f x) : ℝ) * |jac f z| := by
  have hc : Continuous (jac f) :=
    ContinuousLinearMap.continuous_det.comp (h.smooth.continuous_fderiv (by norm_num))
  rcases (h.nonsing x hx).lt_or_gt with hneg | hpos
  · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hneg)] with z hz
    simp [sgn, not_lt.mpr hneg.le, hneg, abs_of_neg hz]
  · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hpos)] with z hz
    simp [sgn, hpos, abs_of_pos hz]

/-- A regular zero contributes the sign of its Jacobian times the total
integral of the test function. The neighbourhood lies inside any prescribed
neighbourhood of the zero. -/
theorem Regular.integral_local (h : Regular U f) (hx : x ∈ zeros U f)
    {V : Set (Space n)} (hV : V ∈ 𝓝 x) :
    ∃ W : Set (Space n), IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ b : Space n → ℝ, Continuous b →
        (∀ y, ε ≤ ‖y‖ → b y = 0) →
        (∫ z in W, jac f z * b (f z)) = (sgn (jac f x) : ℝ) * ∫ y, b y := by
  let L := (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero (h.nonsing x hx)
  have hd : HasStrictFDerivAt f (L : Space n →L[ℝ] Space n) x := by
    rw [show (L : Space n →L[ℝ] Space n) = fderiv ℝ f x from
      (fderiv ℝ f x).coe_toContinuousLinearEquivOfDetNeZero (h.nonsing x hx)]
    exact h.smooth.hasStrictFDerivAt (by norm_num)
  let e := hd.toOpenPartialHomeomorph f
  have he : e.source ∈ 𝓝 x := e.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source
  obtain ⟨W, hw, ho, hxw⟩ :=
    mem_nhds_iff.mp (inter_mem hV (inter_mem he (h.jac_sign_near hx)))
  have hi : Set.InjOn f W := e.injOn.mono (fun _ hz => (hw hz).2.1)
  have him : f '' W ∈ 𝓝 0 := by
    rw [← hx.2, ← hd.map_nhds_eq_of_equiv]
    exact image_mem_map (ho.mem_nhds hxw)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp him
  refine ⟨W, ho, hxw, fun _ hz => (hw hz).1, ε, hε, ?_⟩
  intro b _ hb
  have hb' : (∫ y in f '' W, b y) = ∫ y, b y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    refine hb _ (le_of_not_gt fun hlt => hy (hball ?_))
    rwa [Metric.mem_ball, dist_zero_right]
  have hdf (z) (_ : z ∈ W) : HasFDerivWithinAt f (fderiv ℝ f z) W z :=
    (h.smooth.hasStrictFDerivAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  rw [← hb', integral_image_eq_integral_abs_det_fderiv_smul volume ho.measurableSet hdf hi b,
    ← integral_const_mul]
  refine setIntegral_congr_fun ho.measurableSet ?_
  intro z hz
  change jac f z * b (f z) = (sgn (jac f x) : ℝ) * (|jac f z| * b (f z))
  rw [← mul_assoc, ← (hw hz).2.2]

end BrouwerDegree
