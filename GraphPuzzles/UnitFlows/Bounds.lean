module

public import GraphPuzzles.UnitFlows.Config

@[expose] public section

/-! # Bounds on the two translations at a zero of the test map -/

noncomputable section
namespace GraphPuzzles.UnitFlows

/-- A mean-zero horizontal polygon whose translated vertices have Euclidean
length below L has its horizontal centre and height strictly inside the bounds. -/
private theorem polygon_bounds {L d : ℝ} {z a : ℂ} {b : ℝ} {r : Fin 5 → ℂ}
    (hL : 0 < L) (hr : mean r = 0)
    (h : ∀ j, ‖frame d z (L • a + r j, L * (1 + b) / 2)‖ < L) :
    ‖a‖ < 1 ∧ b < 1 := by
  have hs (j : Fin 5) : ‖L • a + r j‖ ^ 2 + (L * (1 + b) / 2) ^ 2 < L ^ 2 := by
    have hj := pow_lt_pow_left₀ (h j) (norm_nonneg _) (by decide : 2 ≠ 0)
    rw [norm_frame_sq] at hj
    exact hj
  constructor
  · have hc : ∑ j, r j = 0 := by simpa [mean] using hr
    have ht : ‖∑ j, (L • a + r j)‖ < ∑ _j : Fin 5, L := by
      refine (norm_sum_le _ _).trans_lt (Finset.sum_lt_sum_of_nonempty
        Finset.univ_nonempty fun j _ => ?_)
      nlinarith [hs j, sq_nonneg (L * (1 + b) / 2)]
    norm_num [Finset.sum_add_distrib, hc, nsmul_eq_mul, norm_mul, norm_smul,
      Real.norm_of_nonneg hL.le] at ht
    apply lt_of_mul_lt_mul_left _ hL.le
    linarith
  · have ht : L * (1 + b) / 2 < L := by
      nlinarith [hs 0, sq_nonneg ‖L • a + r 0‖]
    apply lt_of_mul_lt_mul_left _ hL.le
    linarith

theorem test_bounds {M : Seminorm ℝ E} {L d : ℝ} {x : X} (hL : 1 < L)
    (hb : ∀ w, M w = 1 → ‖w‖ < L) (hz : test M L d x = 0) :
    ‖x.2.2.1‖ < 1 ∧ ‖x.2.2.2.1‖ < 1 ∧ x.2.2.2.2.1 < 1 ∧ x.2.2.2.2.2 < 1 := by
  let c := spoke M d x
  have ha (j : Fin 5) : ‖frame d x.2.1 (outer L x c j)‖ < L :=
    hb _ (sub_eq_zero.mp (congrArg (fun y : Y => y.2.1 j) hz))
  have hb' (j : Fin 5) : ‖frame d x.2.1 (innerPt L x c j)‖ < L :=
    hb _ (sub_eq_zero.mp (congrArg (fun y : Y => y.2.2 j) hz))
  have hp := polygon_bounds (zero_lt_one.trans hL) (mean_p c) ha
  have hq := polygon_bounds (zero_lt_one.trans hL) (mean_q c) hb'
  exact ⟨hp.1, hq.1, hp.2, hq.2⟩

end GraphPuzzles.UnitFlows
