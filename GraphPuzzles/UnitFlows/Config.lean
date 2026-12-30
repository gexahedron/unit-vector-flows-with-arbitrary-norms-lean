module

public import GraphPuzzles.UnitFlows.Space
public import GraphPuzzles.UnitFlows.Frame
public import GraphPuzzles.UnitFlows.Polygon
public import GraphPuzzles.UnitFlows.Homotopy
public import GraphPuzzles.UnitFlows.Target

@[expose] public section

/-!
# The two polygons in a moving frame

The first component of the test is the mean of the normalized spokes.
The remaining components record the ten signed errors in edge lengths.
The real coordinates of the two heights range from −1 to 1 before
rescaling to the interval from 0 to L.
-/

noncomputable section
namespace GraphPuzzles.UnitFlows

def dir (s : Fin 5 → ℝ) (j : Fin 5) : ℂ :=
  regular j * Complex.exp (↑(s j) * Complex.I)

def spoke (M : Seminorm ℝ E) (d : ℝ) (x : X) (j : Fin 5) : ℂ :=
  (M (frame d x.2.1 (dir x.1 j, 0)))⁻¹ • dir x.1 j

def outer (L : ℝ) (x : X) (c : Fin 5 → ℂ) (j : Fin 5) : ℂ × ℝ :=
  (L • x.2.2.1 + p c j, L * (1 + x.2.2.2.2.1) / 2)

def innerPt (L : ℝ) (x : X) (c : Fin 5 → ℂ) (j : Fin 5) : ℂ × ℝ :=
  (L • x.2.2.2.1 + q c j, L * (1 + x.2.2.2.2.2) / 2)

def test (M : Seminorm ℝ E) (L d : ℝ) (x : X) : Y :=
  let c := spoke M d x
  (mean c, fun j => M (frame d x.2.1 (outer L x c j)) - 1,
    fun j => M (frame d x.2.1 (innerPt L x c j)) - 1)

@[simp] theorem norm_dir (s : Fin 5 → ℝ) (j : Fin 5) : ‖dir s j‖ = 1 := by
  simp [dir, Complex.norm_exp_ofReal_mul_I]

theorem spoke_pos (M : Seminorm ℝ E) (hM : Positive M) (d : ℝ) (x : X) (j : Fin 5) :
    0 < M (frame d x.2.1 (dir x.1 j, 0)) := by
  apply hM
  intro h
  have e := norm_frame_sq d x.2.1 (dir x.1 j, 0)
  simp [h] at e

theorem spoke_unit (M : Seminorm ℝ E) (hM : Positive M) (d : ℝ) (x : X) (j : Fin 5) :
    M (frame d x.2.1 (spoke M d x j, 0)) = 1 := by
  let r := M (frame d x.2.1 (dir x.1 j, 0))
  have hr : 0 < r := spoke_pos M hM d x j
  rw [show (spoke M d x j, (0:ℝ)) = r⁻¹ • (dir x.1 j, (0:ℝ)) by simp [r, spoke],
    map_smul, map_smul_eq_mul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
  exact inv_mul_cancel₀ hr.ne'

end GraphPuzzles.UnitFlows
