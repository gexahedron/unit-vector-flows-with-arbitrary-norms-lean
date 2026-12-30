module

public import GraphPuzzles.UnitFlows.Config

@[expose] public section

/-!
# Continuity and cyclic symmetry of the length equations

Inside the central disc the metric is Euclidean, so the choice of frame
drops out. Outside it, rotation of the disc by one fifth of a turn rotates
the frame by two fifths. The same permutation acts on both polygons.
-/

noncomputable section

namespace GraphPuzzles.UnitFlows

theorem test_continuous (N : Seminorm ℝ E) (hN : Positive N) (L : ℝ) :
    Continuous fun y : ℝ × ℝ × X => test (blend N y.1) L y.2.1 y.2.2 := by
  have hc : Continuous fun y : ℝ × ℝ × X => spoke (blend N y.1) y.2.1 y.2.2 := by
    apply continuous_pi
    intro j
    have hd : Continuous fun y : ℝ × ℝ × X => dir y.2.2.1 j := by unfold dir; fun_prop
    unfold spoke
    refine Continuous.smul (f := fun a : ℝ × ℝ × X =>
      ((blend N a.1) ((frame a.2.1 a.2.2.2.1) (dir a.2.2.1 j, 0)))⁻¹) ?_ hd
    apply Continuous.inv₀
    · apply blend_continuous <;> fun_prop
    · intro y
      exact (spoke_pos _ (blend_positive N hN y.1) y.2.1 y.2.2 j).ne'
  unfold test outer innerPt
  fun_prop

private theorem frame_blend_turn (N : Seminorm ℝ E) (t : ℝ) (z : ℂ)
    (h : t = 0 ∨ 1 / 2 ≤ ‖z‖) (u : ℂ) (r : ℝ) :
    blend N t (frame 1 (ω * z) ((ω ^ 2)⁻¹ * u, r)) =
      blend N t (frame 1 z (u, r)) := by
  rcases h with rfl | hz
  · rw [blend_zero]
    change ‖frame 1 _ _‖ = ‖frame 1 _ _‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_frame_sq, norm_frame_sq]
    simp [norm_pow]
  · rw [frame_rotate ω z norm_ω hz, mul_inv_cancel_left₀ (pow_ne_zero _ ω_ne_zero)]

private theorem dir_turn (x : X) (j : Fin 5) :
    dir (turn x).1 j = (ω ^ 2)⁻¹ * dir x.1 (j + 2) := by
  change dir (fun i => x.1 (i + 2)) j = _
  rw [dir, dir, regular_add, regular_two, mul_comm (regular j) (ω ^ 2), mul_assoc,
    inv_mul_cancel_left₀ (pow_ne_zero _ ω_ne_zero)]

private theorem spoke_turn (N : Seminorm ℝ E) (t : ℝ) (x : X)
    (h : t = 0 ∨ 1 / 2 ≤ ‖x.2.1‖) :
    spoke (blend N t) 1 (turn x) = fun j => (ω ^ 2)⁻¹ * spoke (blend N t) 1 x (j + 2) := by
  funext j
  rw [spoke, spoke, dir_turn, show (turn x).2.1 = ω * x.2.1 by rfl,
    frame_blend_turn N t x.2.1 h, mul_smul_comm]

theorem test_turn (N : Seminorm ℝ E) (L t : ℝ) (x : X)
    (h : t = 0 ∨ 1 / 2 ≤ ‖x.2.1‖) :
    test (blend N t) L 1 (turn x) = turnY (test (blend N t) L 1 x) := by
  simp only [test, spoke_turn N t x h, turnY, mean_shift, outer, innerPt, p_shift, q_shift]
  simp only [turn, LinearMap.coe_mk, AddHom.coe_mk, ← mul_smul_comm, ← mul_add,
    frame_blend_turn N t x.2.1 h]

end GraphPuzzles.UnitFlows
