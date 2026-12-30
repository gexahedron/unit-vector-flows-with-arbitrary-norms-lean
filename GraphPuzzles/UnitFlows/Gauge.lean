module

public import GraphPuzzles.UnitFlows.Space
public import Mathlib.Algebra.Order.GroupWithZero.Finset
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The gauge of the parameter domain

The maximum controls the disc, centres and heights, and also the five
angular gaps. The gauge vanishes precisely along the redundant direction
of a common shift of all five offsets.
-/

noncomputable section

namespace GraphPuzzles.UnitFlows

open Finset

@[fun_prop] theorem continuous_gauge : Continuous gauge := by
  refine continuous_snd.norm.max (Continuous.finset_sup'_apply
    (f := fun (i : Fin 5) (x : X) ↦ (x.1 i - x.1 (i + 1)) / (2 * Real.pi / 5))
    univ_nonempty (fun i _ ↦ ?_))
  fun_prop

theorem gauge_turn (x : X) : gauge (turn x) = gauge x := by
  unfold gauge
  apply congrArg₂ max
  · simp [turn, Prod.norm_def, norm_pow]
  · let f (i : Fin 5) := (x.1 i - x.1 (i + 1)) / (2 * Real.pi / 5)
    have h : Function.Surjective (fun i : Fin 5 ↦ i + 2) :=
      (Equiv.addRight 2).surjective
    have hs := sup'_comp_eq_image (f := fun i : Fin 5 ↦ i + 2) univ_nonempty f
    simpa only [turn, LinearMap.coe_mk, AddHom.coe_mk, image_univ_of_surjective h,
      f, Function.comp_def, add_right_comm _ (1 : Fin 5) 2] using hs

theorem gauge_smul {r : ℝ} (hr : 0 ≤ r) (x : X) : gauge (r • x) = r * gauge x := by
  simp only [gauge, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
    norm_smul, Real.norm_of_nonneg hr, mul_max_of_nonneg _ _ hr, mul₀_sup' hr,
    ← mul_sub, mul_div_assoc]

theorem gauge_pole (u v : ℝ) : gauge (pole u v) = max |u| |v| := by
  simp [gauge, pole, Prod.norm_def, Real.norm_eq_abs]

theorem gauge_nonneg (x : X) : 0 ≤ gauge x :=
  (norm_nonneg _).trans (le_max_left _ _)

theorem gauge_eq_zero {x : X} (h : gauge x = 0) :
    x.2 = 0 ∧ ∀ i, x.1 i = x.1 0 := by
  have hmax := max_le_iff.mp h.le
  refine ⟨norm_eq_zero.mp (le_antisymm hmax.1 (norm_nonneg _)), fun i ↦ ?_⟩
  have inc (j : Fin 5) : x.1 j ≤ x.1 (j + 1) := by
    have hj := (sup'_le_iff _ _).mp hmax.2 j (mem_univ j)
    rw [div_le_iff₀ (by positivity), zero_mul] at hj
    exact sub_nonpos.mp hj
  have h₀ : x.1 0 ≤ x.1 1 := inc 0
  have h₁ : x.1 1 ≤ x.1 2 := inc 1
  have h₂ : x.1 2 ≤ x.1 3 := inc 2
  have h₃ : x.1 3 ≤ x.1 4 := inc 3
  have h₄ : x.1 4 ≤ x.1 0 := inc 4
  fin_cases i
  · rfl
  · exact le_antisymm (h₁.trans (h₂.trans (h₃.trans h₄))) h₀
  · exact le_antisymm (h₂.trans (h₃.trans h₄)) (h₀.trans h₁)
  · exact le_antisymm (h₃.trans h₄) ((h₀.trans h₁).trans h₂)
  · exact le_antisymm h₄ (((h₀.trans h₁).trans h₂).trans h₃)

theorem gauge_lt_one {x : X} (h : ‖x.2‖ < 1)
    (g : ∀ i, x.1 i - x.1 (i + 1) < 2 * Real.pi / 5) : gauge x < 1 :=
  max_lt h ((sup'_lt_iff _).mpr fun i _ ↦ (div_lt_one (by positivity)).mpr (g i))

end GraphPuzzles.UnitFlows
