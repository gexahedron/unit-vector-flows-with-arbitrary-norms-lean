module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The five regular directions and their chord lengths -/

noncomputable section

namespace GraphPuzzles.UnitFlows

open Real

/-- Counterclockwise rotation through one fifth of a turn. -/
def ω : ℂ := Complex.exp (↑(2 * π / 5 : ℝ) * Complex.I)

theorem primitive_ω : IsPrimitiveRoot ω 5 := by
  convert Complex.isPrimitiveRoot_exp 5 (by decide) using 1
  unfold ω
  congr 1
  push_cast
  ring

@[simp] theorem norm_ω : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem ω_ne_zero : ω ≠ 0 := Complex.exp_ne_zero _

@[simp] theorem ω_pow_five : ω ^ 5 = 1 := primitive_ω.pow_eq_one

theorem ω_pow_add (j k : Fin 5) : ω ^ (j + k).val = ω ^ j.val * ω ^ k.val := by
  rw [← pow_add]
  change ω ^ ((j.val + k.val) % 5) = _
  simpa only [← primitive_ω.eq_orderOf] using pow_mod_orderOf ω (j.val + k.val)

def regular (j : Fin 5) : ℂ := ω ^ j.val

@[simp] theorem norm_regular (j : Fin 5) : ‖regular j‖ = 1 := by
  simp [regular, norm_pow]

theorem regular_add (j k : Fin 5) : regular (j + k) = regular j * regular k :=
  ω_pow_add j k

@[simp] theorem regular_zero : regular 0 = 1 := pow_zero ω
@[simp] theorem regular_one : regular 1 = ω := pow_one ω
@[simp] theorem regular_two : regular 2 = ω ^ 2 := rfl

theorem regular_injective : Function.Injective regular :=
  fun i j h => Fin.ext (primitive_ω.pow_inj i.isLt j.isLt h)

theorem sum_regular : ∑ j, regular j = 0 := by
  rw [show (∑ j, regular j) = ∑ j ∈ Finset.range 5, ω ^ j from
    Fin.sum_univ_eq_sum_range (fun i => ω ^ i) 5]
  exact primitive_ω.geom_sum_eq_zero (by decide)

private theorem chord_gt_one (x : ℝ) (hl : π / 3 < x) (hr : x ≤ π) :
    1 < ‖1 - Complex.exp (↑x * Complex.I)‖ := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) hr hl
  rw [Real.cos_pi_div_three] at h
  have he : ‖1 - Complex.exp (↑x * Complex.I)‖ ^ 2 = 2 - 2 * Real.cos x := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one,
      Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.conj_re, Complex.exp_ofReal_mul_I_re]
    ring
  nlinarith [norm_nonneg (1 - Complex.exp (↑x * Complex.I))]

theorem one_lt_norm_sub_ω : 1 < ‖1 - ω‖ :=
  chord_gt_one _ (by linarith [pi_pos]) (by linarith [pi_pos])

theorem one_lt_norm_sub_ω_sq : 1 < ‖1 - ω ^ 2‖ := by
  have h : ω ^ 2 = Complex.exp (↑(4 * π / 5 : ℝ) * Complex.I) := by
    rw [ω, pow_two, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h]
  exact chord_gt_one _ (by linarith [pi_pos]) (by linarith [pi_pos])

end GraphPuzzles.UnitFlows
