module

public import GraphPuzzles.VectorFlows.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Four unit vectors in a strictly convex plane

The chord argument of Theorem 3.5 uses circles translated by an arbitrary
nonzero vector. Compare parallel chords with the same displacement on one
side of the line of translation. A shorter distance from that line would
allow one of the chords to be prolonged in the ball.
-/

namespace GraphPuzzles.VectorFlows

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x y z : X}

/-- A square section contains nontrivial segments in the unit sphere. -/
theorem strict_not_square (hs : StrictNorm X) : ¬ SquarePlane X := by
  rintro ⟨u, v, h⟩
  have huv : ‖u + v‖ = 1 := by simpa using h 1 1
  have huv' : ‖u + -v‖ = 1 := by simpa using h 1 (-1)
  have hu : ‖u‖ = 1 := by simpa using h 1 0
  have hv : ‖v‖ = 1 := by simpa using h 0 1
  have hne : u + v ≠ u + -v := by
    intro he
    have hz : (2 : ℝ) • v = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp (add_left_cancel he)
    have hn := congrArg norm hz
    norm_num [norm_smul, hv] at hn
  have hlt := hs _ _ huv huv' hne
  rw [show (u + v) + (u + -v) = (2 : ℝ) • u by module, norm_smul, hu] at hlt
  norm_num at hlt

/-- Prolonging a nondegenerate chord beyond either end leaves the ball. -/
private theorem beyond_chord (hs : StrictNorm X) (hx : x ≠ 0) (hy : ‖y‖ = 1)
    (hxy : ‖y + x‖ = 1) {a : ℝ} (ha : 0 < a) : 1 < ‖y - a • x‖ := by
  let v := y + x
  let w := y - a • x
  change 1 < ‖w‖
  change ‖v‖ = 1 at hxy
  have hn : ‖(1 + a) • y‖ = 1 + a := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hy, mul_one]
  by_contra! hw
  have hw' : ‖w‖ = 1 := by
    have h := norm_add_le w (a • v)
    rw [show w + a • v = (1 + a) • y by dsimp [w, v]; module,
        hn, norm_smul, Real.norm_eq_abs, abs_of_pos ha, hxy] at h
    linarith
  have hne : w ≠ v := by
    intro h
    have hz : (1 + a) • x = 0 := by
      calc
        _ = v - w := by dsimp [v, w]; module
        _ = 0 := by rw [h, sub_self]
    exact (smul_ne_zero (by linarith : (1 + a) ≠ 0) hx) hz
  have hlt := hs w v hw' hxy hne
  rcases le_total a 1 with h | h
  · have hi := norm_add_le (a • (w + v)) ((1 - a) • w)
    rw [show a • (w + v) + (1 - a) • w = (1 + a) • y by dsimp [w, v]; module,
        hn, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos ha, abs_of_nonneg (sub_nonneg.mpr h), hw'] at hi
    linarith [mul_lt_mul_of_pos_left hlt ha]
  · have hi := norm_add_le (w + v) ((a - 1) • v)
    rw [show w + v + (a - 1) • v = (1 + a) • y by dsimp [w, v]; module,
        hn, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h), hxy] at hi
    linarith

/-- Each unit intersection point lies at least as far along x as the
point on the segment from x/2 to y at the same transverse coordinate. -/
private theorem along_chord (hs : StrictNorm X) (hx : x ≠ 0) (hx' : ‖x‖ < 2)
    (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hxz : ‖x - z‖ = 1)
    {a b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (he : a • x + b • y = z) :
    (1 - b) / 2 ≤ a ∧ ((1 - b) / 2 = a → z = y) := by
  let m := (1 - b) / 2
  have hm : 0 ≤ m := by dsimp [m]; linarith
  have h := norm_add_le (m • x) (b • y)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hm, abs_of_nonneg hb, hy] at h
  change m ≤ a ∧ (m = a → z = y)
  constructor
  · by_contra! ham
    have hh := beyond_chord hs (neg_ne_zero.mpr hx) hz (by
      rw [show z + -x = -(x - z) by abel, norm_neg, hxz]) (sub_pos.mpr ham)
    rw [show z - (m - a) • -x = m • x + b • y by rw [← he]; module] at hh
    linarith [mul_le_mul_of_nonneg_left hx'.le hm, show 2 * m = 1 - b by dsimp [m]; ring]
  · rintro rfl
    have he' : b = 1 := by
      by_contra! hne
      have hm' : 0 < m := by dsimp [m]; linarith [hne.lt_of_le hb']
      rw [he, hz] at h
      linarith [mul_lt_mul_of_pos_left hx' hm', show 2 * m = 1 - b by dsimp [m]; ring]
    rw [← he, show m = 0 by dsimp [m]; rw [he']; norm_num, he', zero_smul, zero_add, one_smul]

private theorem nearer_chord (hs : StrictNorm X) (hx : x ≠ 0) (hx' : ‖x‖ < 2)
    (hy : ‖y‖ = 1) (hxy : ‖x - y‖ = 1) (hz : ‖z‖ = 1) (hxz : ‖x - z‖ = 1)
    {a b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (he : a • x + b • y = z) : z = y := by
  obtain ⟨ha, heq⟩ := along_chord hs hx hx' hy hz hxz hb hb' he
  have ha' := (along_chord hs hx hx' hxy hxz (by rw [sub_sub_cancel, hz])
    hb hb' (a := 1 - a - b) (by rw [← he]; module)).1
  exact heq (by linarith)

private theorem same_side_chord (hs : StrictNorm X) (hx : x ≠ 0) (hx' : ‖x‖ < 2)
    (hy : ‖y‖ = 1) (hxy : ‖x - y‖ = 1) (hz : ‖z‖ = 1) (hxz : ‖x - z‖ = 1)
    {a b : ℝ} (hb : 0 ≤ b) (he : a • x + b • y = z) : z = y := by
  rcases le_total b 1 with h | h
  · exact nearer_chord hs hx hx' hy hxy hz hxz hb h he
  · symm
    apply nearer_chord hs hx hx' hz hxz hy hxy (a := -(b⁻¹ * a)) (inv_nonneg.mpr hb)
      (inv_le_one_of_one_le₀ h)
    rw [← he]
    calc
      _ = (b⁻¹ * b) • y := by module
      _ = y := by rw [inv_mul_cancel₀ (by linarith : b ≠ 0), one_smul]

variable [FiniteDimensional ℝ X]

/-- A nonzero translate of the strictly convex unit circle meets it in
at most two points, interchanged by reflection in x/2. -/
theorem strict_two_choices (hd : Module.finrank ℝ X = 2)
    (hs : StrictNorm X) (hx : x ≠ 0)
    (hy : ‖y‖ = 1) (hxy : ‖x - y‖ = 1) (hz : ‖z‖ = 1) (hxz : ‖x - z‖ = 1) :
    z = y ∨ z = x - y := by
  by_cases he : y = x - y
  · left
    have hx2 : ‖x‖ = 2 := by
      have hh : x = (2 : ℝ) • y := by rw [two_smul, eq_sub_iff_add_eq.mp he]
      rw [hh, norm_smul, hy]
      norm_num
    have hz' : z = x - z := by
      by_contra hn
      have h := hs _ _ hz hxz hn
      rw [add_sub_cancel, hx2] at h
      exact lt_irrefl _ h
    have h : (2 : ℝ) • (z - y) = 0 := by
      rw [smul_sub, two_smul, two_smul, eq_sub_iff_add_eq.mp hz', eq_sub_iff_add_eq.mp he, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (by norm_num))
  have hx' := hs _ _ hy hxy he
  rw [add_sub_cancel] at hx'
  have hi : LinearIndependent ℝ ![x, y] := by
    refine linearIndependent_fin2.mpr ⟨norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero), ?_⟩
    intro a
    change a • y ≠ x
    intro ha
    rw [← ha, show a • y - y = (a - 1) • y by module, norm_smul,
        Real.norm_eq_abs, hy, mul_one] at hxy
    rcases (abs_eq zero_le_one).mp hxy with h | h
    · have h2 : a = 2 := by linarith
      rw [← ha, h2, norm_smul, hy] at hx'
      norm_num at hx'
    · exact hx (by rw [← ha, show a = 0 by linarith, zero_smul])
  have hspan : Submodule.span ℝ {x, y} = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [show ({x, y} : Set X) = Set.range ![x, y] by simp [Set.pair_comm], finrank_span_eq_card hi,
        Fintype.card_fin, finrank_top, hd]
  have hmem : z ∈ Submodule.span ℝ {x, y} := by rw [hspan]; exact Submodule.mem_top
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
  rcases le_total 0 b with h | h
  · exact .inl (same_side_chord hs hx hx' hy hxy hz hxz h hab)
  · right
    apply same_side_chord hs hx hx' hxy (by rw [sub_sub_cancel, hy]) hz hxz
      (a := a + b) (neg_nonneg.mpr h)
    rw [← hab]
    module

/-- Four unit vectors summing to zero form two antipodal pairs. -/
theorem strict_four_pairs (hd : Module.finrank ℝ X = 2) (hs : StrictNorm X)
    {u v w t : X} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ht : ‖t‖ = 1)
    (hsum : u + v + w + t = 0) :
    (v = -u ∧ t = -w) ∨ (w = -u ∧ t = -v) ∨ (w = -v ∧ t = -u) := by
  have h : u + v = -(w + t) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc, hsum])
  by_cases h0 : u + v = 0
  · left
    exact ⟨eq_neg_of_add_eq_zero_right h0, eq_neg_of_add_eq_zero_right (by
      rwa [h0, eq_comm, neg_eq_zero] at h)⟩
  have hw' : u + v - -w = -t := by rw [h]; abel
  rcases strict_two_choices hd hs h0 hu (by rw [add_sub_cancel_left, hv])
      (show ‖-w‖ = 1 by rw [norm_neg, hw]) (by rw [hw', norm_neg, ht]) with he | he
  · right; left
    have hh : w = -u := neg_eq_iff_eq_neg.mp he
    refine ⟨hh, ?_⟩
    rw [hh, neg_neg, add_sub_cancel_left] at hw'
    exact neg_eq_iff_eq_neg.mp hw'.symm
  · right; right
    rw [add_sub_cancel_left] at he
    have hh : w = -v := neg_eq_iff_eq_neg.mp he
    refine ⟨hh, ?_⟩
    rw [hh, neg_neg, add_sub_cancel_right] at hw'
    exact neg_eq_iff_eq_neg.mp hw'.symm

end GraphPuzzles.VectorFlows
