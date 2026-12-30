module

public import GraphPuzzles.UnitFlows.Roots
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp

@[expose] public section

/-!
# Primitives of the cyclic differences

The two circulant formulas invert the difference operators on sequences of
mean zero. Applied to arbitrary input, they discard its constant component.
At the regular directions, taking norms in each difference equation computes
the radii without evaluating either circulant explicitly.
-/

noncomputable section

namespace GraphPuzzles.UnitFlows

def mean (c : Fin 5 → ℂ) : ℂ := (∑ j, c j) / 5

def p (c : Fin 5 → ℂ) (j : Fin 5) : ℂ :=
  (-2 * c j + 2 * c (j + 1) + c (j + 2) - c (j + 4)) / 5

def q (c : Fin 5 → ℂ) (j : Fin 5) : ℂ :=
  (2 * c j - 2 * c (j + 2) - c (j + 4) + c (j + 3)) / 5

@[fun_prop] theorem continuous_mean : Continuous mean := by unfold mean; fun_prop
@[fun_prop] theorem continuous_p : Continuous p := by unfold p; fun_prop
@[fun_prop] theorem continuous_q : Continuous q := by unfold q; fun_prop

theorem mean_shift (c : Fin 5 → ℂ) (u : ℂ) (k : Fin 5) :
    mean (fun i => u * c (i + k)) = u * mean c := by
  have h : (∑ i, c (i + k)) = ∑ i, c i := Equiv.sum_comp (Equiv.addRight k) c
  rw [mean, ← Finset.mul_sum, h, mean, mul_div_assoc]

theorem p_shift (c : Fin 5 → ℂ) (u : ℂ) (k j : Fin 5) :
    p (fun i => u * c (i + k)) j = u * p c (j + k) := by
  simp only [p, add_right_comm j _ k]
  ring

theorem q_shift (c : Fin 5 → ℂ) (u : ℂ) (k j : Fin 5) :
    q (fun i => u * c (i + k)) j = u * q c (j + k) := by
  simp only [q, add_right_comm j _ k]
  ring

theorem mean_p (c : Fin 5 → ℂ) : mean (p c) = 0 := by
  simp only [mean, Fin.sum_univ_five, p]
  ring!

theorem mean_q (c : Fin 5 → ℂ) : mean (q c) = 0 := by
  simp only [mean, Fin.sum_univ_five, q]
  ring!

theorem p_sub (c : Fin 5 → ℂ) (j : Fin 5) : p c (j - 1) - p c j = c j - mean c := by
  fin_cases j <;> simp only [mean, Fin.sum_univ_five, p] <;> ring!

theorem q_sub (c : Fin 5 → ℂ) (j : Fin 5) : q c j - q c (j - 2) = c j - mean c := by
  fin_cases j <;> simp only [mean, Fin.sum_univ_five, q] <;> ring!

@[simp] theorem mean_regular : mean regular = 0 := by simp [mean, sum_regular]

theorem p_regular_add (j k : Fin 5) : p regular (j + k) = regular k * p regular j := by
  have h := p_shift regular 1 k j
  simp only [one_mul, regular_add, mul_comm _ (regular k)] at h
  rw [← h]
  simpa using p_shift regular (regular k) 0 j

theorem q_regular_add (j k : Fin 5) : q regular (j + k) = regular k * q regular j := by
  have h := q_shift regular 1 k j
  simp only [one_mul, regular_add, mul_comm _ (regular k)] at h
  rw [← h]
  simpa using q_shift regular (regular k) 0 j

theorem norm_p_regular (j : Fin 5) : ‖p regular j‖ = ‖1 - ω‖⁻¹ := by
  have h := p_sub regular (j + 1)
  rw [add_sub_cancel_right, p_regular_add, regular_one, mean_regular, sub_zero,
      ← one_sub_mul] at h
  have t := congrArg norm h
  rw [norm_mul, norm_regular] at t
  exact eq_inv_of_mul_eq_one_right t

theorem norm_q_regular (j : Fin 5) : ‖q regular j‖ = ‖1 - ω ^ 2‖⁻¹ := by
  have h := q_sub regular (j + 2)
  rw [add_sub_cancel_right, q_regular_add, regular_two, mean_regular, sub_zero,
      ← sub_one_mul] at h
  have t := congrArg norm h
  rw [norm_mul, norm_sub_rev, norm_regular] at t
  exact eq_inv_of_mul_eq_one_right t

theorem norm_p_regular_lt_one (j : Fin 5) : ‖p regular j‖ < 1 := by
  rw [norm_p_regular]
  exact inv_lt_one_of_one_lt₀ one_lt_norm_sub_ω

theorem norm_q_regular_lt_one (j : Fin 5) : ‖q regular j‖ < 1 := by
  rw [norm_q_regular]
  exact inv_lt_one_of_one_lt₀ one_lt_norm_sub_ω_sq

end GraphPuzzles.UnitFlows
