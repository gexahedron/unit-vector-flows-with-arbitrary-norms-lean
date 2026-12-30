module

public import GraphPuzzles.UnitFlows.Config
public import GraphPuzzles.UnitFlows.Boundary

@[expose] public section

/-!
# Reading the flow from a zero

The two primitives give conservation after the mean vanishes. The unit
normal of the frame records the heights of the respective polygons.
-/

noncomputable section

namespace GraphPuzzles.UnitFlows

open scoped InnerProductSpace

private theorem dir_eq_of_gap_zero {s : Fin 5 → ℝ} {i : Fin 5}
    (h : s i - s (i + 1) = 2 * Real.pi / 5) : dir s i = dir s (i + 1) := by
  unfold dir
  rw [regular_add, regular_one, mul_assoc, ω, ← Complex.exp_add, ← add_mul,
    ← Complex.ofReal_add, show 2 * Real.pi / 5 + s (i + 1) = s i by linarith]

/-- A zero gives a coplanar unit vector flow. Under strict convexity
it also excludes a collapsed angular gap and either vanishing height. -/
theorem test_zero {M : Seminorm ℝ E} (hM : Positive M) (hs : Strict M)
    {L d : ℝ} {x : X} (hz : test M L d x = 0) :
    HasFlow M ∧ (∀ i : Fin 5, x.1 i - x.1 (i + 1) ≠ 2 * Real.pi / 5) ∧
      1 + x.2.2.2.2.1 ≠ 0 ∧ 1 + x.2.2.2.2.2 ≠ 0 := by
  let c := spoke M d x
  let Q := frame d x.2.1
  let A := fun j => Q (outer L x c j)
  let B := fun j => Q (innerPt L x c j)
  let C := fun j => Q (c j, 0)
  let u := Q (0, 1)
  have hm : mean c = 0 := congrArg Prod.fst hz
  have hf : IsFlow M A B C := by
    intro j
    refine ⟨sub_eq_zero.mp (congrArg (fun y : Y => y.2.1 j) hz),
      sub_eq_zero.mp (congrArg (fun y : Y => y.2.2 j) hz), spoke_unit M hM d x j, ?_, ?_⟩
    · change Q (outer _ _ _ _) - Q (outer _ _ _ _) = Q _
      rw [← map_sub]
      apply congrArg Q
      ext1 <;> simp [outer, p_sub, hm]
    · change Q (innerPt _ _ _ _) - Q (innerPt _ _ _ _) = Q _
      rw [← map_sub]
      apply congrArg Q
      ext1 <;> simp [innerPt, q_sub, hm]
  have hu : ‖u‖ = 1 := norm_frame_normal _ _
  have hc (j) : ⟪u, C j⟫_ℝ = 0 := inner_frame d x.2.1 (c j, 0)
  obtain ⟨hi, hv⟩ := boundary hM hs hf hu hc
  refine ⟨⟨A, B, C, hf, u, hu, hc⟩, ?_, ?_, ?_⟩
  · intro i h
    have hne : ∀ j : Fin 5, j ≠ j + 1 := by decide
    apply hne i
    apply hi
    simp only [C, c, spoke, dir_eq_of_gap_zero h]
  · intro h
    apply (hv 0).1
    simp [u, A, Q, inner_frame, outer, h]
  · intro h
    apply (hv 0).2
    simp [u, B, Q, inner_frame, innerPt, h]

end GraphPuzzles.UnitFlows
