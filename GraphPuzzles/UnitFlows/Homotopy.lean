module

public import GraphPuzzles.UnitFlows.Compactness

@[expose] public section

/-!
# A deformation from the Euclidean norm

Taking the positive parts of both coefficients extends the deformation
continuously to the entire real line. A common bound on the Euclidean
radii of all the unit spheres suffices for both polygons.
-/

noncomputable section

namespace GraphPuzzles.UnitFlows

open scoped NNReal

def blend (N : Seminorm ℝ E) (t : ℝ) : Seminorm ℝ E :=
  (1 - t).toNNReal • normSeminorm ℝ E + t.toNNReal • N

theorem blend_apply (N : Seminorm ℝ E) (t : ℝ) (x : E) :
    blend N t x = max (1 - t) 0 * ‖x‖ + max t 0 * N x := rfl

@[simp] theorem blend_zero (N : Seminorm ℝ E) : blend N 0 = normSeminorm ℝ E := by
  simp [blend]

@[simp] theorem blend_one (N : Seminorm ℝ E) : blend N 1 = N := by
  simp [blend]

theorem blend_positive (N : Seminorm ℝ E) (hN : Positive N) (t : ℝ) :
    Positive (blend N t) := by
  intro x hx
  rw [blend_apply]
  by_cases ht : t < 1
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (lt_max_of_lt_left (sub_pos.mpr ht)) (norm_pos_iff.mpr hx))
      (mul_nonneg (le_max_right _ _) (apply_nonneg N x))
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (le_max_right _ _) (norm_nonneg x))
      (mul_pos (lt_max_of_lt_left (by linarith)) (hN x hx))

theorem blend_strict (N : Seminorm ℝ E) (hs : Strict N) (t : ℝ) :
    Strict (blend N t) := by
  by_cases ht : t < 1
  · rw [blend, add_comm]
    exact strict_add_euclidean _ _ ((sub_pos.mpr ht).trans_le (Real.le_coe_toNNReal _))
  have ht' : 0 < t := by linarith
  have hscale (x : E) : blend N t x = N (t • x) := by
    rw [blend_apply, max_eq_right (sub_nonpos.mpr (le_of_not_gt ht)), max_eq_left ht'.le,
      zero_mul, zero_add, map_smul_eq_mul, Real.norm_of_nonneg ht'.le]
  intro x y hx hy hxy
  rw [hscale, smul_add]
  exact hs _ _ ((hscale x).symm.trans hx) ((hscale y).symm.trans hy)
    ((smul_right_injective E ht'.ne').ne hxy)

@[fun_prop] theorem blend_continuous {X : Type*} [TopologicalSpace X] (N : Seminorm ℝ E)
    {t : X → ℝ} {x : X → E} (ht : Continuous t) (hx : Continuous x) :
    Continuous fun p ↦ blend N (t p) (x p) := by
  simp only [blend_apply]
  exact (((continuous_const.sub ht).max continuous_const).mul hx.norm).add
    ((ht.max continuous_const).mul ((seminorm_continuous N).comp hx))

theorem continuous_blend (N : Seminorm ℝ E) :
    Continuous fun p : ℝ × E ↦ blend N p.1 p.2 :=
  blend_continuous N continuous_fst continuous_snd

theorem exists_bound (N : Seminorm ℝ E) (hN : Positive N) :
    ∃ L : ℝ, 1 < L ∧ ∀ t x, blend N t x = 1 → ‖x‖ < L := by
  obtain ⟨c, hc, h⟩ := exists_lowerBound N hN
  refine ⟨max 3 (2 / c + 1), lt_max_of_lt_left (by norm_num), fun t x hx ↦ ?_⟩
  rw [blend_apply] at hx
  rcases le_total t (1 / 2) with ht | ht
  · apply lt_max_of_lt_left
    have hhalf : 1 / 2 ≤ max (1 - t) 0 := le_max_of_le_left (by linarith)
    linarith [mul_le_mul_of_nonneg_right hhalf (norm_nonneg x),
      mul_nonneg (le_max_right t 0) (apply_nonneg N x)]
  · apply lt_max_of_lt_right
    have hhalf := ht.trans (le_max_left t 0)
    have hnx : N x ≤ 2 := by
      linarith [mul_le_mul_of_nonneg_right hhalf (apply_nonneg N x),
        mul_nonneg (le_max_right (1 - t) 0) (norm_nonneg x)]
    have hr : ‖x‖ ≤ 2 / c := (le_div_iff₀' hc).mpr ((h x).trans hnx)
    exact hr.trans_lt (lt_add_one _)

end GraphPuzzles.UnitFlows
