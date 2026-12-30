module

public import GraphPuzzles.VectorFlows.Basic
public import GraphPuzzles.VectorFlows.CardPlane
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The exceptional directions of a normed circle

We use the long segments in Brass's argument for Lemma 3.3. We need only the
two-colouring consequence, so we track the unit hexagons meeting at each
direction. A triangle here is a triple of unit vectors with zero sum. Each
triangle and its negative give a unit hexagon. If distinct triangles contain
a vector x, their other vectors lie on two parallel supporting lines with
direction x. Each of these lines meets the circle in a segment longer than
one. We show that at most one vector paired with x can itself be exceptional
when the ball is not a parallelogram.
-/

namespace GraphPuzzles.VectorFlows.Brass

variable {X : Type*} [NormedAddCommGroup X] {x y z : X}

/-- Two members of a zero-sum triple of unit vectors. -/
def Paired (x y : X) : Prop := ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖x + y‖ = 1

theorem Paired.symm (p : Paired x y) : Paired y x :=
  ⟨p.2.1, p.1, (add_comm y x) ▸ p.2.2⟩

theorem Paired.neg (p : Paired x y) : Paired (-x) (-y) := by
  exact ⟨by rw [norm_neg, p.1], by rw [norm_neg, p.2.1],
    by rw [← neg_add, norm_neg, p.2.2]⟩

theorem Paired.third (p : Paired x y) : Paired x (-(x + y)) :=
  ⟨p.1, by rw [norm_neg, p.2.2], by rw [show x + -(x+y) = -y by abel, norm_neg, p.2.1]⟩

/-- Two distinct unit hexagons contain this direction. -/
def Exceptional (x : X) : Prop :=
  ∃ y z, Paired x y ∧ Paired x z ∧ z ≠ y ∧ z ≠ -(x + y)

/-- Every ordinary vector belongs to at most one triangle. -/
theorem Paired.ordinary (p : Paired x y) (hx : ¬ Exceptional x) (q : Paired x z) :
    z = y ∨ z = -(x + y) := by
  by_contra! h
  exact hx ⟨y, z, p, q, h.1, h.2⟩

theorem Paired.other (_p : Paired x y) (hx : Exceptional x) :
    ∃ z, Paired x z ∧ z ≠ y ∧ z ≠ -(x+y) := by
  obtain ⟨a,b,ha,hb,hne,hd⟩ := hx
  by_contra! h
  have t {u} (hu : Paired x u) : u = y ∨ u = -(x+y) := or_iff_not_imp_left.mpr (h u hu)
  rcases t ha with h₁ | h₁ <;> rcases t hb with h₂ | h₂
  · exact hne (h₂.trans h₁.symm)
  · exact hd (by rw [h₁, h₂])
  · exact hd (by rw [h₁, h₂]; abel)
  · exact hne (h₂.trans h₁.symm)

variable [NormedSpace ℝ X]

/-- Extrapolating a unit chord. A point a x + b y on the circle
whose x-coordinate is nonpositive has b at most one. -/
private theorem extrapolate {a b : ℝ} (hy : ‖y‖ = 1) (h : ‖x+y‖ = 1)
    (hu : ‖a • x + b • y‖ = 1) (ha : a ≤ 0) : b ≤ 1 := by
  have ht := norm_sub_le (a • x + b • y) (a • (x+y))
  rw [show a • x + b • y - a • (x+y) = (b-a) • y by module,
    hu, norm_smul, norm_smul, hy, h, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos ha] at ht
  linarith [le_abs_self (b-a)]

/-- In coordinates given by x,y the two ends of each unit chord
parallel to x have second coordinate of absolute value at most one. -/
private theorem coeff_le (p : Paired x y) (q : Paired x z) {a b : ℝ}
    (e : z = a • x + b • y) : b ≤ 1 := by
  rcases le_total a 0 with ha | ha
  · exact extrapolate p.2.1 p.2.2 (e ▸ q.2.1) ha
  rcases le_or_gt (b-1) a with hb | hb
  · have h : ‖-x + (x+y)‖ = 1 := by rw [neg_add_cancel_left, p.2.1]
    refine extrapolate (a := b-1-a) p.2.2 h ?_ (by linarith)
    rw [show (b-1-a) • (-x) + b • (x+y) = x+z by rw [e]; module, q.2.2]
  · have h := norm_sub_le z (a • x)
    rw [show z - a • x = b • y by rw [e]; module, q.2.1, norm_smul, norm_smul, p.1, p.2.1,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha] at h
    linarith [le_abs_self b]

private theorem coeff_abs (p : Paired x y) (q : Paired x z) {a b : ℝ}
    (e : z = a • x + b • y) : |b| ≤ 1 := by
  refine abs_le.mpr ⟨?_, coeff_le p q e⟩
  have h := coeff_le p q.third (a := -1-a) (b := -b) (by rw [e]; module)
  linarith

private theorem coeff_eq (p : Paired x y) (q : Paired x z) {a b : ℝ}
    (e : z = a • x + b • y) : b = 1 ∨ b = -1 := by
  have hb : b ≠ 0 := by
    intro hz
    rw [hz, zero_smul, add_zero] at e
    have hu := q.2.1
    have hv := q.2.2
    rw [e, norm_smul, Real.norm_eq_abs, p.1, mul_one] at hu
    rw [e, show x + a • x = (1 + a) • x by module, norm_smul, Real.norm_eq_abs, p.1,
      mul_one] at hv
    rcases (abs_eq zero_le_one).mp hu with rfl | rfl <;> norm_num at hv
  have ha := coeff_abs p q e
  have hi := coeff_abs q p (a := -(b⁻¹ * a)) (b := b⁻¹) (by
    rw [e, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul]
    module)
  rw [abs_inv, inv_le_one₀ (abs_pos.mpr hb)] at hi
  exact (abs_eq zero_le_one).mp (ha.antisymm hi)

variable [FiniteDimensional ℝ X]

private theorem coordinates (hX : Module.finrank ℝ X = 2) (p : Paired x y) (z : X) :
    ∃ a b : ℝ, z = a • x + b • y := by
  have hi : LinearIndependent ℝ ![x, y] := by
    refine linearIndependent_fin2.mpr ⟨norm_ne_zero_iff.mp (p.2.1.trans_ne one_ne_zero), ?_⟩
    intro t
    change t • y ≠ x
    intro e
    have h := p.1
    have h' := p.2.2
    rw [← e, norm_smul, Real.norm_eq_abs, p.2.1, mul_one] at h
    rw [← e, show t • y + y = (t + 1) • y by module, norm_smul, Real.norm_eq_abs, p.2.1,
      mul_one] at h'
    rcases (abs_eq zero_le_one).mp h with rfl | rfl <;> norm_num at h'
  have he : Submodule.span ℝ {x,y} = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [show ({x, y} : Set X) = Set.range ![x,y] by simp [Set.pair_comm], finrank_span_eq_card hi,
      Fintype.card_fin, finrank_top, hX]
  obtain ⟨a,b,h⟩ := Submodule.mem_span_pair.mp (show z ∈ Submodule.span ℝ {x,y} by
    rw [he]; exact Submodule.mem_top)
  exact ⟨a,b,h.symm⟩

/-- One of the two ends of another unit chord is a nontrivial translate of y. -/
private theorem translate (hX : Module.finrank ℝ X = 2) (p : Paired x y) (hx : Exceptional x) :
    ∃ t : ℝ, t ≠ 0 ∧ Paired x (t • x + y) := by
  obtain ⟨z, q, hz, hz'⟩ := p.other hx
  obtain ⟨a,b,e⟩ := coordinates hX p z
  rcases coeff_eq p q e with rfl | rfl
  · simp only [one_smul] at e
    exact ⟨a, fun ha => hz (by simp [e, ha]), e ▸ q⟩
  · have eq : -(x+z) = (-1-a) • x + y := by rw [e]; module
    refine ⟨-1-a, fun ha => hz' ?_, eq ▸ q.third⟩
    rw [e, show a = -1 by linarith]
    module

omit [FiniteDimensional ℝ X] in
/-- The two chords through y with opposite directions give a support bound. -/
private theorem opposite {a b t : ℝ} (hy : ‖y‖ = 1) (h : ‖x+y‖ = 1)
    (ht : t < 0) (hq : ‖t • x + y‖ = 1) (hu : ‖a • x + b • y‖ = 1) : b ≤ 1 := by
  rcases le_total a 0 with ha | ha
  · exact extrapolate hy h hu ha
  have hi := norm_sub_le (a • (t • x + y)) (t • (a • x + b • y))
  rw [show a • (t • x + y) - t • (a • x + b • y) = (a-t*b) • y by module,
    norm_smul, norm_smul, norm_smul, hy, hq, hu, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg ha, abs_of_neg ht] at hi
  by_contra! hgt
  linarith [le_abs_self (a-t*b), mul_lt_mul_of_neg_left hgt ht]

/-- A supporting line through y parallel to x. -/
private theorem support (hX : Module.finrank ℝ X = 2) (p : Paired x y) (hx : Exceptional x)
    (a b : ℝ) (hu : ‖a • x + b • y‖ = 1) : b ≤ 1 := by
  obtain ⟨t, ht, q⟩ := translate hX p hx
  rcases ht.lt_or_gt with hl | hl
  · exact opposite p.2.1 p.2.2 hl q.2.1 hu
  · have h : ‖-x + (x+y)‖ = 1 := by rw [neg_add_cancel_left, p.2.1]
    apply opposite (a := b-a) p.2.2 h (neg_neg_of_pos hl)
    · rw [show -t • (-x) + (x+y) = x+(t • x+y) by module, q.2.2]
    · rw [show (b-a) • (-x) + b • (x+y) = a • x+b • y by module, hu]

/-- Two exceptional directions through a third one would force a square.
The translate of x along y has a negative coefficient, by the supporting
line parallel to x. Hence the supporting line parallel to z through x
must be parallel to y as well. -/
theorem unique_exceptional (hX : Module.finrank ℝ X = 2) (hn : ¬ SquarePlane X)
    (hx : Exceptional x) (p : Paired x y) (q : Paired x z)
    (hy : Exceptional y) (hz : Exceptional z) : z = y := by
  obtain ⟨t, ht, ht'⟩ := translate hX p.symm hy
  have h₁ := support hX p hx 1 (t+1) (by
    rw [show (1 : ℝ) • x + (t+1) • y = y+(t • y+x) by module, ht'.2.2])
  have hlt : t < 0 := lt_of_le_of_ne (by linarith) ht
  obtain ⟨a,b,e⟩ := coordinates hX q.symm y
  have h₂ := support hX q.symm hz (t*a) (t*b+1) (by
    rw [show (t*a) • z + (t*b+1) • x = t • y+x by rw [e]; module, ht'.2.1])
  have h₃ := support hX q.symm hz a (b+1) (by
    rw [show a • z + (b+1) • x = x+y by rw [e]; module, p.2.2])
  have hb : b = 0 := by
    refine le_antisymm (by linarith) ?_
    by_contra! h
    linarith [mul_pos_of_neg_of_neg hlt h]
  rw [hb, zero_smul, add_zero] at e
  have hu := p.2.1
  rw [e, norm_smul, Real.norm_eq_abs, q.2.1, mul_one] at hu
  rcases (abs_eq zero_le_one).mp hu with rfl | rfl
  · simpa using e.symm
  · have eq : y = -z := by simp [e]
    have hm := p.2.2
    rw [eq, ← sub_eq_add_neg] at hm
    exact (hn ⟨x, z, norm_square_plane q.1 q.2.1 q.2.2 hm⟩).elim

end GraphPuzzles.VectorFlows.Brass
