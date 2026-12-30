module

public import GraphPuzzles.UnitFlows.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A contraction of the twice-rotating frame

Compose two half-turns. The first is about the real axis. The second axis
moves continuously from the north pole to the equator over the disc.
The radial factor is constant outside the disc of radius 1/2.
-/

noncomputable section
namespace GraphPuzzles.UnitFlows

open scoped InnerProductSpace ComplexConjugate

def xyz : ℂ × ℝ →ₗ[ℝ] E where
  toFun p := !₂[p.1.re, p.1.im, p.2]
  map_add' p q := by
    ext i
    fin_cases i <;> simp
  map_smul' r p := by
    ext i
    fin_cases i <;> simp

private theorem xyz_norm_sq (p : ℂ × ℝ) :
    ‖xyz p‖ ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
  simp [Fin.sum_univ_succ, xyz, sq, add_assoc]

def firstTurn : ℂ × ℝ →ₗ[ℝ] E where
  toFun p := xyz (conj p.1, -p.2)
  map_add' p q := by
    rw [← map_add]
    simp [Prod.mk_add_mk, add_comm]
  map_smul' r p := by
    change xyz _ = r • xyz _
    rw [← map_smul]
    simp [Prod.smul_mk]

def halfTurn (u : E) : E →ₗ[ℝ] E where
  toFun p := (2 * ⟪u, p⟫_ℝ) • u - p
  map_add' p q := by
    simp only [inner_add_right, mul_add, add_smul]
    abel
  map_smul' r p := by
    simp only [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
    rw [mul_left_comm]

private theorem halfTurn_inner {u : E} (hu : ‖u‖ ^ 2 = 1) (x y : E) :
    ⟪halfTurn u x, halfTurn u y⟫_ℝ = ⟪x, y⟫_ℝ := by
  change ⟪(2 * ⟪u, x⟫_ℝ) • u - x, (2 * ⟪u, y⟫_ℝ) • u - y⟫_ℝ = _
  rw [inner_sub_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
    real_inner_comm u x]
  ring

def horizontal (d : ℝ) (z : ℂ) : ℂ :=
  (max 0 (min 1 d) / max (1 / 2) ‖z‖ : ℝ) • z

private theorem norm_horizontal_le (d : ℝ) (z : ℂ) : ‖horizontal d z‖ ≤ 1 := by
  have hd : 0 ≤ max 0 (min 1 d) := le_max_left _ _
  have hd' : max 0 (min 1 d) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hz : 0 < max (1 / 2) ‖z‖ := lt_max_of_lt_left (by norm_num)
  rw [horizontal, norm_smul, Real.norm_of_nonneg (div_nonneg hd hz.le), div_mul_eq_mul_div,
    div_le_iff₀ hz, one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg z) hd').trans (le_max_right _ _)

def axis (d : ℝ) (z : ℂ) : E :=
  xyz (horizontal d z, Real.sqrt (1 - ‖horizontal d z‖ ^ 2))

private theorem axis_norm_sq (d : ℝ) (z : ℂ) : ‖axis d z‖ ^ 2 = 1 := by
  have h := norm_horizontal_le d z
  simp only [axis, xyz_norm_sq]
  rw [Real.sq_sqrt (by nlinarith [norm_nonneg (horizontal d z)])]
  ring

/-- A continuous family of orthogonal frames extending the double rotation. -/
def frame (d : ℝ) (z : ℂ) : ℂ × ℝ →ₗ[ℝ] E :=
  (halfTurn (axis d z)).comp firstTurn

@[fun_prop]
theorem continuous_frame {X : Type*} [TopologicalSpace X] {d : X → ℝ} {z : X → ℂ}
    {p : X → ℂ × ℝ} (hd : Continuous d) (hz : Continuous z) (hp : Continuous p) :
    Continuous fun x => frame (d x) (z x) (p x) := by
  have h₁ : Continuous fun x => horizontal (d x) (z x) := by
    have hpos (x : X) : max (1 / 2) ‖z x‖ ≠ 0 :=
      ne_of_gt (lt_max_of_lt_left (by norm_num))
    unfold horizontal
    fun_prop (disch := exact hpos _)
  have h₂ : Continuous fun x => axis (d x) (z x) :=
    xyz.continuous_of_finiteDimensional.comp
      (h₁.prodMk (continuous_const.sub (h₁.norm.pow 2)).sqrt)
  have h₃ := firstTurn.continuous_of_finiteDimensional.comp hp
  exact (((continuous_const (y := (2 : ℝ))).mul (h₂.inner (𝕜 := ℝ) h₃)).smul h₂).sub h₃

theorem norm_frame_sq (d : ℝ) (z : ℂ) (p : ℂ × ℝ) :
    ‖frame d z p‖ ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frame, LinearMap.comp_apply,
    halfTurn_inner (axis_norm_sq d z), real_inner_self_eq_norm_sq]
  change ‖xyz (conj p.1, -p.2)‖ ^ 2 = _
  simp [xyz_norm_sq]

theorem inner_frame (d : ℝ) (z : ℂ) (p : ℂ × ℝ) :
    ⟪frame d z (0, 1), frame d z p⟫_ℝ = p.2 := by
  rw [frame, LinearMap.comp_apply, LinearMap.comp_apply, halfTurn_inner (axis_norm_sq d z)]
  simp [firstTurn, xyz, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]

theorem norm_frame_normal (d : ℝ) (z : ℂ) : ‖frame d z (0, 1)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_frame_sq]
  simp

theorem frame_zero (z : ℂ) : frame 0 z = frame 0 0 := by
  simp [frame, axis, horizontal]

private theorem halfTurn_equator {u : ℂ} (hu : ‖u‖ = 1) (x : ℂ) (h : ℝ) :
    halfTurn (xyz (u, 0)) (firstTurn (x, h)) = xyz (u ^ 2 * x, h) := by
  have hu' : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
  ext i
  fin_cases i <;>
    simp [halfTurn, firstTurn, xyz, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_succ, sq]
  · linear_combination x.re * hu'
  · linear_combination -x.im * hu'

private theorem frame_equator {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) (x : ℂ) (h : ℝ) :
    frame 1 z (x, h) = xyz ((z / ‖z‖) ^ 2 * x, h) := by
  have hz' : ‖z‖ ≠ 0 := by linarith
  have hu : ‖z / ‖z‖‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hz']
  have hz'' : horizontal 1 z = z / ‖z‖ := by
    rw [horizontal, max_eq_right hz]
    simp [Complex.real_smul, div_eq_mul_inv, mul_comm]
  simp only [frame, LinearMap.comp_apply, axis, hz'', hu, one_pow, sub_self, Real.sqrt_zero]
  exact halfTurn_equator hu x h

theorem frame_rotate (u z : ℂ) (hl : ‖u‖ = 1) (hz : 1 / 2 ≤ ‖z‖) (x : ℂ) (h : ℝ) :
    frame 1 (u * z) (x, h) = frame 1 z (u ^ 2 * x, h) := by
  have hm : ‖u * z‖ = ‖z‖ := by rw [norm_mul, hl, one_mul]
  rw [frame_equator (hm.symm ▸ hz : 1 / 2 ≤ ‖u * z‖), frame_equator hz, hm]
  congr 2
  ring

end GraphPuzzles.UnitFlows
