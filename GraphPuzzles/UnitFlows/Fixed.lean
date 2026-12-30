module

public import GraphPuzzles.UnitFlows.Config

@[expose] public section

/-!
# The two fixed coordinates

On the fixed square the spokes are regular and the metric is Euclidean.
Each polygon then has a length error depending only on its own height.
The error changes sign from the lower to the upper side of the square.
-/

noncomputable section
namespace GraphPuzzles.UnitFlows

def signOK (t a : ℝ) : Prop := (t = -1 → a < 0) ∧ (t = 1 → 0 < a)

private def lengthError (L r t : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 + (L * (1 + t) / 2) ^ 2) - 1

private theorem lengthError_sign {L r : ℝ} (hL : 1 < L) (hr : 0 ≤ r) (hr' : r < 1)
    (t : ℝ) : signOK t (lengthError L r t) := by
  constructor
  · rintro rfl
    simpa [lengthError, Real.sqrt_sq hr, sub_neg] using hr'
  · rintro rfl
    rw [lengthError, sub_pos, Real.lt_sqrt zero_le_one]
    nlinarith [sq_nonneg r]

private theorem norm_frame_error (L t : ℝ) (x : ℂ) :
    ‖frame 1 0 (x, L * (1 + t) / 2)‖ - 1 = lengthError L ‖x‖ t := by
  unfold lengthError
  rw [← norm_frame_sq 1 0 (x, L * (1 + t) / 2), Real.sqrt_sq (norm_nonneg _)]

private theorem spoke_pole (u v : ℝ) :
    spoke (normSeminorm ℝ E) 1 (pole u v) = regular := by
  funext j
  have h : ‖frame 1 0 (regular j, 0)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_frame_sq]
    simp
  simp [spoke, pole, dir, h]

theorem test_pole {L : ℝ} (hL : 1 < L) (u v : ℝ) :
    ∃ a b : ℝ, test (normSeminorm ℝ E) L 1 (pole u v) = (0, fun _ => a, fun _ => b) ∧
      signOK u a ∧ signOK v b := by
  refine ⟨lengthError L ‖p regular 0‖ u, lengthError L ‖q regular 0‖ v, ?_,
    lengthError_sign hL (norm_nonneg _) (norm_p_regular_lt_one 0) u,
    lengthError_sign hL (norm_nonneg _) (norm_q_regular_lt_one 0) v⟩
  simp only [test, spoke_pole, mean_regular]
  simp only [outer, innerPt, pole, smul_zero, zero_add]
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · simpa only [norm_p_regular] using! norm_frame_error L u (p regular j)
  · simpa only [norm_q_regular] using! norm_frame_error L v (q regular j)

end GraphPuzzles.UnitFlows
