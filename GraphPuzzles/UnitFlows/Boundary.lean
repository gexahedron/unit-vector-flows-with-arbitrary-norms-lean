module

public import GraphPuzzles.UnitFlows.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The strictly convex boundary lemma

On the planar unit circle there are only two unit-distance neighbours of
a point. We prove the needed uniqueness by comparing parallel chords,
then use the resulting two choices to exclude a closed walk of length five.
-/

noncomputable section

namespace GraphPuzzles.UnitFlows

open scoped InnerProductSpace

variable {N : Seminorm ℝ E} {u x y z : E}

private theorem unit_ne_zero (hx : N x = 1) : x ≠ 0 := by
  rintro rfl
  simp at hx

private theorem unit_double (hx : N x = 1) : N (x + x) = 2 := by
  rw [← two_smul ℝ, map_smul_eq_mul, hx]
  norm_num

private theorem unit_sub_rev (h : N (x - y) = 1) : N (y - x) = 1 := by
  rw [← neg_sub, map_neg_eq_map, h]

/-- Prolonging a nondegenerate chord beyond either end leaves the ball. -/
private theorem beyond_chord (hs : Strict N) (hx : N x = 1) (hy : N y = 1)
    (hxy : N (y + x) = 1) {a : ℝ} (ha : 0 < a) : 1 < N (y - a • x) := by
  let v := y + x
  let w := y - a • x
  change 1 < N w
  change N v = 1 at hxy
  have hn : N ((1 + a) • y) = 1 + a := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by linarith), hy, mul_one]
  by_contra! hw
  have hw' : N w = 1 := by
    have h := map_add_le_add N w (a • v)
    rw [show w + a • v = (1 + a) • y by dsimp [w, v]; module,
        hn, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ha, hxy] at h
    linarith
  have hne : w ≠ v := by
    intro h
    have hz : (1 + a) • x = 0 := by
      calc
        _ = v - w := by dsimp [v, w]; module
        _ = 0 := by rw [h, sub_self]
    exact (smul_ne_zero (by linarith : (1 + a) ≠ 0) (unit_ne_zero hx)) hz
  have hlt := hs w v hw' hxy hne
  rcases le_total a 1 with h | h
  · have hi := map_add_le_add N (a • (w + v)) ((1 - a) • w)
    rw [show a • (w + v) + (1 - a) • w = (1 + a) • y by dsimp [w, v]; module,
        hn, map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos ha, abs_of_nonneg (sub_nonneg.mpr h), hw'] at hi
    linarith [mul_lt_mul_of_pos_left hlt ha]
  · have hi := map_add_le_add N (w + v) ((a - 1) • v)
    rw [show w + v + (a - 1) • v = (1 + a) • y by dsimp [w, v]; module,
        hn, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h), hxy] at hi
    linarith

/-- If the parallel unit chord at z lies between the origin and the one
at y, its two ends force the shift a along x to vanish. -/
private theorem nearer_chord (hs : Strict N) (hx : N x = 1) (hy : N y = 1)
    (hxy : N (x - y) = 1) (hz : N z = 1) (hxz : N (x - z) = 1)
    {a b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (he : a • x + b • y = z) : z = y := by
  have hnx : N (-x) = 1 := by rw [map_neg_eq_map, hx]
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have h := beyond_chord hs hnx hz (unit_sub_rev hxz) (neg_pos.mpr ha)
    rw [show z - (-a) • (-x) = b • y by rw [← he]; module,
        map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hb, hy] at h
    linarith
  · rw [ha, zero_smul, zero_add] at he
    rw [← he, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hb, hy, mul_one] at hz
    rw [← he, hz, one_smul]
  · have h := beyond_chord hs hnx hxz (by
      rw [show x - z + -x = -z by module, map_neg_eq_map, hz]) ha
    have hi := map_add_le_add N ((1 - b) • x) (b • (x - y))
    rw [show x - z - a • (-x) = (1 - b) • x + b • (x - y) by rw [← he]; module] at h
    rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hb'), abs_of_nonneg hb, hx, hxy] at hi
    linarith

private theorem same_side_chord (hs : Strict N) (hx : N x = 1) (hy : N y = 1)
    (hxy : N (x - y) = 1) (hz : N z = 1) (hxz : N (x - z) = 1)
    {a b : ℝ} (hb : 0 ≤ b) (he : a • x + b • y = z) : z = y := by
  rcases le_total b 1 with h | h
  · exact nearer_chord hs hx hy hxy hz hxz hb h he
  · symm
    apply nearer_chord hs hx hz hxz hy hxy (a := -(b⁻¹ * a)) (inv_nonneg.mpr hb)
      (inv_le_one_of_one_le₀ h)
    rw [← he]
    calc
      _ = (b⁻¹ * b) • y := by module
      _ = y := by rw [inv_mul_cancel₀ (by linarith : b ≠ 0), one_smul]

private def OnCircle (N : Seminorm ℝ E) (u x : E) : Prop :=
  N x = 1 ∧ ⟪u, x⟫_ℝ = 0

private theorem OnCircle.rev (h : OnCircle N u (x - y)) : OnCircle N u (y - x) := by
  refine ⟨unit_sub_rev h.1, ?_⟩
  rw [← neg_sub, inner_neg_right, h.2, neg_zero]

/-- A unit chord on this circle gives a basis of the plane. -/
private theorem chord_span (hu : ‖u‖ = 1) (hx : OnCircle N u x) (hy : OnCircle N u y)
    (hz : OnCircle N u z) (hxy : OnCircle N u (x - y)) :
    ∃ a b : ℝ, a • x + b • y = z := by
  have hi : LinearIndependent ℝ ![x, y] := by
    refine linearIndependent_fin2.mpr ⟨unit_ne_zero hy.1, ?_⟩
    intro a
    change a • y ≠ x
    intro he
    have h := hx.1
    have h' := hxy.1
    rw [← he, map_smul_eq_mul, Real.norm_eq_abs, hy.1, mul_one] at h
    rw [← he, show a • y - y = (a - 1) • y by module, map_smul_eq_mul, Real.norm_eq_abs, hy.1, mul_one] at h'
    rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl <;> norm_num at h'
  let H := LinearMap.ker (innerₗ E u)
  have hH : H ≠ ⊤ := by
    intro he
    have h : u ∈ H := by rw [he]; exact Submodule.mem_top
    change ⟪u, u⟫_ℝ = 0 at h
    simp [hu] at h
  have hspan : Submodule.span ℝ {x, y} = H := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.insert_subset_iff.mpr
        ⟨show x ∈ H from hx.2, Set.singleton_subset_iff.mpr (show y ∈ H from hy.2)⟩)
    · have h := Submodule.finrank_lt hH
      rw [finrank_euclideanSpace_fin] at h
      rw [show ({x, y} : Set E) = Set.range ![x, y] by simp [Set.pair_comm], finrank_span_eq_card hi,
          Fintype.card_fin]
      exact Nat.le_of_lt_succ h
  rw [← Submodule.mem_span_pair, hspan]
  exact hz.2

private theorem two_choices (hs : Strict N) (hu : ‖u‖ = 1)
    (hx : OnCircle N u x) (hy : OnCircle N u y) (hz : OnCircle N u z)
    (hxy : OnCircle N u (x - y)) (hxz : OnCircle N u (x - z)) : z = y ∨ z = x - y := by
  obtain ⟨a, b, he⟩ := chord_span hu hx hy hz hxy
  rcases le_total 0 b with h | h
  · exact .inl (same_side_chord hs hx.1 hy.1 hxy.1 hz.1 hxz.1 h he)
  · right
    apply same_side_chord hs hx.1 hxy.1 (by rw [sub_sub_cancel, hy.1]) hz.1 hxz.1
      (a := a + b) (neg_nonneg.mpr h)
    rw [← he]
    module

private theorem no_three (hs : Strict N) (hu : ‖u‖ = 1)
    (hx : OnCircle N u x) (hy : OnCircle N u y) (hz : OnCircle N u z)
    (hxy : OnCircle N u (x - y)) (hyz : OnCircle N u (y - z))
    (hzx : OnCircle N u (z - x)) : False := by
  have h := (two_choices hs hu hx hy hz hxy hzx.rev).resolve_left
    (sub_ne_zero.mp (unit_ne_zero hyz.rev.1))
  have h' := (two_choices hs hu hy hx hz hxy.rev hyz).resolve_left
    (sub_ne_zero.mp (unit_ne_zero hzx.1))
  have hn := unit_double hz.1
  rw [show z + z = (x - y) + (y - x) from congrArg₂ (· + ·) h h',
      sub_add_sub_cancel, sub_self, map_zero] at hn
  norm_num at hn

/-- A five-step walk cannot close. Any backtrack would leave a triangle,
so the recurrence is forced at every turn. -/
private theorem no_five (hs : Strict N) (hu : ‖u‖ = 1) {a b c d e : E}
    (ha : OnCircle N u a) (hb : OnCircle N u b) (hc : OnCircle N u c)
    (hd : OnCircle N u d) (he : OnCircle N u e)
    (hab : OnCircle N u (a - b)) (hbc : OnCircle N u (b - c))
    (hcd : OnCircle N u (c - d)) (hde : OnCircle N u (d - e))
    (hea : OnCircle N u (e - a)) : False := by
  rcases two_choices hs hu hb ha hc hab.rev hbc with h | ec
  · rw [h] at hcd
    exact no_three hs hu ha hd he hcd hde hea
  rcases two_choices hs hu hc hb hd hbc.rev hcd with h | ed
  · rw [h] at hde
    exact no_three hs hu hb he ha hde hea hab
  rcases two_choices hs hu hd hc he hcd.rev hde with h | ee
  · rw [h] at hea
    exact no_three hs hu hc ha hb hea hab hbc
  rcases two_choices hs hu he hd ha hde.rev hea with h | ea
  · rw [h] at hab
    exact no_three hs hu hd hb hc hab hbc hcd
  have h : b = 0 := by
    calc
      b = a - (e - d) := by rw [ee, ed, ec]; module
      _ = 0 := by rw [ea, sub_self]
  exact unit_ne_zero hb.1 h

private theorem avoid_plane (hs : Strict N) (hu : ‖u‖ = 1) (A : Fin 5 → E) (s : Fin 5)
    (ha : ∀ j, N (A j) = 1) (hc : ∀ j, OnCircle N u (A j - A (j - s))) (j : Fin 5) :
    ⟪u, A j⟫_ℝ ≠ 0 := by
  intro hj
  have hstep {i} (h : OnCircle N u (A i)) : OnCircle N u (A (i - s)) := by
    have hi := (hc i).2
    rw [inner_sub_right, h.2, zero_sub, neg_eq_zero] at hi
    exact ⟨ha _, hi⟩
  have h : OnCircle N u (A j) := ⟨ha j, hj⟩
  have h5 : ∀ i t : Fin 5, i - t - t - t - t - t = i := by decide
  exact no_five hs hu h (hstep h) (hstep (hstep h)) (hstep (hstep (hstep h)))
    (hstep (hstep (hstep (hstep h)))) (hc _) (hc _) (hc _) (hc _)
    (by simpa only [h5] using hc (j - s - s - s - s))

private theorem no_midpoint (hs : Strict N) (hx : N x = 1) (hy : N y = 1) (hz : N z = 1)
    (hxy : N (x - y) = 1) : x - y ≠ y - z := by
  intro h
  have hne : x ≠ z := by
    intro he
    have hd := unit_double hxy
    rw [show (x - y) + (x - y) = (y - z) + (x - y) from congrArg (· + (x - y)) h,
        he, sub_add_sub_cancel, sub_self, map_zero] at hd
    norm_num at hd
  have hlt := hs x z hx hz hne
  rw [sub_eq_sub_iff_add_eq_add.mp h, unit_double hy] at hlt
  exact lt_irrefl _ hlt

/-- Boundary lemma. The spokes are distinct and neither cycle can lie
in their common plane through the origin. -/
theorem boundary {N : Seminorm ℝ E} (_hN : Positive N) (hs : Strict N)
    {A B C : Fin 5 → E} (hf : IsFlow N A B C)
    {u : E} (hu : ‖u‖ = 1) (hc : ∀ j, ⟪u, C j⟫_ℝ = 0) :
    Function.Injective C ∧ ∀ j, ⟪u, A j⟫_ℝ ≠ 0 ∧ ⟪u, B j⟫_ℝ ≠ 0 := by
  have ha (j) := (hf j).1
  have hb (j) := (hf j).2.1
  have ca (j) := (hf j).2.2.2.1
  have cb (j) := (hf j).2.2.2.2
  have oa (j) : OnCircle N u (A (j - 1) - A j) := by
    rw [ca j]
    exact ⟨(hf j).2.2.1, hc j⟩
  have ob (j) : OnCircle N u (B j - B (j - 2)) := by
    rw [cb j]
    exact ⟨(hf j).2.2.1, hc j⟩
  refine ⟨?_, fun j => ⟨avoid_plane hs hu A 1 ha (fun i => (oa i).rev) j,
    avoid_plane hs hu B 2 hb ob j⟩⟩
  have n1 (j) : C (j - 1) ≠ C j := by
    rw [← ca (j - 1), ← ca j]
    exact no_midpoint hs (ha _) (ha _) (ha _) (oa _).1
  have n2 (j) : C j ≠ C (j - 2) := by
    rw [← cb j, ← cb (j - 2)]
    exact no_midpoint hs (hb _) (hb _) (hb _) (ob _).1
  have diff : ∀ i j : Fin 5, i = j ∨ i = j - 1 ∨ j = i - 1 ∨ i = j - 2 ∨ j = i - 2 := by
    decide
  intro i j h
  rcases diff i j with h' | rfl | rfl | rfl | rfl
  · exact h'
  · exact (n1 _ h).elim
  · exact (n1 _ h.symm).elim
  · exact (n2 _ h.symm).elim
  · exact (n2 _ h).elim

end GraphPuzzles.UnitFlows
