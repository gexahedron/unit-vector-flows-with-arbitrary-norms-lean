module

public import GraphPuzzles.UnitFlows.Chains
public import GraphPuzzles.UnitFlows.Gauge
public import Mathlib.Analysis.Convex.Join

@[expose] public section

/-!
# The cones avoid the zero set of the gauge

In the first four cones at least one of the five angular coordinates
is missing. Each subsequent pair of cones uses a new complex coordinate.
On the first cone of the pair this coordinate lies on a fifth-root ray,
so adding a positive real number on the second cone cannot cancel it.
-/

noncomputable section

namespace GraphPuzzles.UnitFlows

namespace ConeGeometry

/-- The five rays through the fifth roots of unity. -/
private def Ray (z : ℂ) : Prop := ∃ r : ℝ, 0 ≤ r ∧ z ^ 5 = r

private theorem Ray.real {r : ℝ} (hr : 0 ≤ r) : Ray r :=
  ⟨r ^ 5, pow_nonneg hr _, (Complex.ofReal_pow r 5).symm⟩

private theorem Ray.zero : Ray 0 := by simpa using Ray.real (le_refl 0)

private theorem Ray.turn {z u : ℂ} (h : Ray z) (hu : u ^ 5 = 1) : Ray (u * z) := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨r, hr, by rw [mul_pow, hu, e, one_mul]⟩

private theorem Ray.nocancel {z : ℂ} (h : Ray z) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    r • (1 : ℂ) + s • z ≠ 0 := by
  obtain ⟨t, ht, e⟩ := h
  intro he
  rw [Complex.real_smul, mul_one, Complex.real_smul, add_comm, ← eq_neg_iff_add_eq_zero] at he
  have hpow : s ^ 5 * t = (-r) ^ 5 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← e, ← mul_pow, he,
      Complex.ofReal_pow, Complex.ofReal_neg]
  have hneg : (-r) ^ 5 < 0 := (by decide : Odd 5).pow_neg (neg_lt_zero.mpr hr)
  exact (mul_nonneg (pow_nonneg hs 5) ht).not_gt (hpow.trans_lt hneg)

/-- Block m first receives a nonzero coordinate in forming dimension m+1. -/
private def Stage (n m : ℕ) (z : ℂ) : Prop :=
  (n ≤ m → z = 0) ∧ (n ≤ m+1 → Ray z)

private def block (n m : ℕ) : ℂ := if m ≤ n ∧ n ≤ m+1 then 1 else 0

private theorem Stage.zero (n m : ℕ) : Stage n m 0 := ⟨fun _ => rfl, fun _ => Ray.zero⟩

private theorem Stage.turn {n m : ℕ} {z u : ℂ} (h : Stage n m z) (hu : u ^ 5 = 1) :
    Stage n m (u * z) :=
  ⟨fun hn => by rw [h.1 hn, mul_zero], fun hn => (h.2 hn).turn hu⟩

private theorem Stage.step {n m : ℕ} {z : ℂ} (h : Stage n m z) {r s : ℝ} (hr : 0 ≤ r) :
    Stage (n+1) m (r • block n m + s • z) := by
  constructor
  · intro hn
    simp [h.1 (by omega), block, show ¬(m ≤ n ∧ n ≤ m+1) by omega]
  · intro hn
    rw [h.1 (by omega), smul_zero, add_zero]
    unfold block
    split
    · rw [Complex.real_smul, mul_one]
      exact Ray.real hr
    · rw [smul_zero]
      exact Ray.zero

private theorem Stage.nocancel {n m : ℕ} {z : ℂ} (h : Stage n m z) (hl : m ≤ n)
    (hu : n ≤ m+1) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    r • block n m + s • z ≠ 0 := by
  rw [block, ite_eq_left ⟨hl, hu⟩]
  exact (h.2 hu).nocancel hr hs

private structure Good (n : ℕ) (x : X) : Prop where
  pos : 0 < gauge x
  nonneg : ∀ i, 0 ≤ x.1 i
  sparse : ∃ t : Finset (Fin 5), t.card < n ∧ ∀ i ∉ t, x.1 i = 0
  disc : Stage n 5 x.2.1
  outer : Stage n 7 x.2.2.1
  inner : Stage n 9 x.2.2.2.1

private theorem Good.rotate {x : X} {n : ℕ} (h : Good n x) : Good n (turn x) := by
  have he : ((ω ^ 2)⁻¹) ^ 5 = 1 := by
    rw [inv_pow, ← pow_mul, Nat.mul_comm, pow_mul, ω_pow_five, one_pow, inv_one]
  refine ⟨by rw [gauge_turn]; exact h.pos, fun i => h.nonneg (i+2), ?_,
    h.disc.turn ω_pow_five, h.outer.turn he, h.inner.turn he⟩
  obtain ⟨t, ht, hz⟩ := h.sparse
  refine ⟨t.image (· - 2), Finset.card_image_le.trans_lt ht, ?_⟩
  intro i hi
  exact hz (i+2) fun hm => hi (Finset.mem_image.mpr ⟨i+2, hm, add_sub_cancel_right i 2⟩)

private theorem apex_angle (n : ℕ) (i : Fin 5) :
    (apex n).1 i = if n ≤ 4 ∧ i = 0 then 1 else 0 := by
  unfold apex
  split_ifs <;> simp_all

private theorem apex_blocks (n : ℕ) :
    (apex n).2.1 = block n 5 ∧ (apex n).2.2.1 = block n 7 ∧
      (apex n).2.2.2.1 = block n 9 := by
  unfold apex
  split_ifs <;> simp only [block, Prod.fst_zero, Prod.snd_zero] <;>
    split_ifs <;> first | exact ⟨rfl, rfl, rfl⟩ | omega

private theorem Good.step {x : X} {n : ℕ} (h : Good n x) (hn : n ≤ 10)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r + s = 1) :
    Good (n+1) (r • apex n + s • x) := by
  obtain ⟨t, ht, hz⟩ := h.sparse
  have hc : (insert 0 t).card < n+1 :=
    (Finset.card_insert_le _ _).trans_lt (Nat.succ_lt_succ ht)
  have he (i : Fin 5) : (r • apex n + s • x).1 i =
      r * (if n ≤ 4 ∧ i = 0 then 1 else 0) + s * x.1 i := by
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, apex_angle]
  have hz' (i : Fin 5) (hi : i ∉ insert 0 t) : (r • apex n + s • x).1 i = 0 := by
    simp only [Finset.mem_insert, not_or] at hi
    simp [he, hi.1, hz i hi.2]
  obtain ⟨hz₁, hz₂, hz₃⟩ := apex_blocks n
  refine ⟨?_, ?_, ⟨insert 0 t, hc, hz'⟩, ?_, ?_, ?_⟩
  · rcases hr.eq_or_lt with hr | hr
    · subst r
      rw [zero_add] at hrs
      rw [hrs, zero_smul, one_smul, zero_add]
      exact h.pos
    refine lt_of_le_of_ne (gauge_nonneg _) ?_
    intro hzero
    obtain ⟨h₂, h₁⟩ := gauge_eq_zero hzero.symm
    by_cases hn₄ : n ≤ 4
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (t := Finset.univ) (hc.trans_le (by simp; omega))
      have e := (h₁ i).symm.trans (hz' i hi)
      rw [he, ite_eq_left ⟨hn₄, rfl⟩, mul_one] at e
      exact (add_pos_of_pos_of_nonneg hr (mul_nonneg hs (h.nonneg 0))).ne e.symm
    by_cases hn₆ : n ≤ 6
    · apply h.disc.nocancel (by omega) hn₆ hr hs
      rw [← hz₁]
      exact congrArg Prod.fst h₂
    by_cases hn₈ : n ≤ 8
    · apply h.outer.nocancel (by omega) hn₈ hr hs
      rw [← hz₂]
      exact congrArg (fun z => z.2.1) h₂
    apply h.inner.nocancel (by omega) hn hr hs
    rw [← hz₃]
    exact congrArg (fun z => z.2.2.1) h₂
  · intro i
    rw [he]
    exact add_nonneg (mul_nonneg hr (by split <;> simp)) (mul_nonneg hs (h.nonneg i))
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, hz₁]
    exact h.disc.step hr
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, hz₂]
    exact h.outer.step hr
  · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, hz₃]
    exact h.inner.step hr

private theorem good_edge {u v u' v' : ℝ} (h : u = u' ∧ u ≠ 0 ∨ v = v' ∧ v ≠ 0)
    {x : X} (hx : x ∈ convexHull ℝ {y | y ∈ [pole u v, pole u' v']}) : Good 1 x := by
  rw [show {y | y ∈ [pole u v, pole u' v']} = {pole u v, pole u' v'} by ext; simp,
    convexHull_pair] at hx
  obtain ⟨r, s, _, _, hrs, rfl⟩ := hx
  have e : r • pole u v + s • pole u' v' = pole (r*u + s*u') (r*v + s*v') := by
    simp [pole]
  rw [e]
  refine ⟨?_, fun _ => le_refl _, ⟨∅, by simp, fun _ _ => rfl⟩, Stage.zero _ _,
    Stage.zero _ _, Stage.zero _ _⟩
  rw [gauge_pole]
  rcases h with ⟨rfl, hu⟩ | ⟨rfl, hv⟩
  · rw [← add_mul, hrs, one_mul]
    exact (abs_pos.mpr hu).trans_le (le_max_left _ _)
  · rw [← add_mul, hrs, one_mul]
    exact (abs_pos.mpr hv).trans_le (le_max_right _ _)

private theorem good_cone {n : ℕ} (hn : n ≤ 10) {l : List X} (hlen : l.length = n + 1)
    (hl : ∀ x ∈ convexHull ℝ {y | y ∈ l}, Good n x)
    {x : X} (hx : x ∈ convexHull ℝ {y | y ∈ apex n :: l}) : Good (n+1) x := by
  have hne : {y | y ∈ l}.Nonempty := by
    cases l with
    | nil => simp at hlen
    | cons a l => exact ⟨a, List.mem_cons_self⟩
  rw [show {y | y ∈ apex n :: l} = insert (apex n) {y | y ∈ l} by ext; simp,
    convexHull_insert hne, mem_convexJoin] at hx
  obtain ⟨z, hz, y, hy, r, s, hr, hs, hrs, rfl⟩ := hx
  rw [Set.mem_singleton_iff.mp hz]
  exact (hl y hy).step hn hr hs hrs

private theorem good_turn {n : ℕ} {l : List X}
    (hl : ∀ x ∈ convexHull ℝ {y | y ∈ l}, Good n x) (i : ℕ) :
    ∀ x ∈ convexHull ℝ {y | y ∈ ((List.map turn)^[i]) l}, Good n x := by
  induction i with
  | zero => exact hl
  | succ i ih =>
    intro x hx
    have hm (q : List X) : {y | y ∈ q.map turn} = turn '' {y | y ∈ q} := by
      ext y
      exact List.mem_map
    rw [Function.iterate_succ_apply', hm, ← turn.image_convexHull] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (ih y hy).rotate

private theorem good_support {n : ℕ} (hn : n ≤ 11) {l : List X}
    (hl : Chains.Support turn apex (pole (-1) (-1)) (pole 1 (-1)) (pole 1 1) (pole (-1) 1) n l) :
    ∀ x ∈ convexHull ℝ {y | y ∈ l}, Good n x := by
  induction hl with
  | base h =>
    intro x hx
    rcases h with rfl | rfl | rfl | rfl <;> exact good_edge (by norm_num) hx
  | step h i hi ih =>
    apply good_turn _ i
    intro x hx
    exact good_cone (by omega) h.length (ih (by omega)) hx

end ConeGeometry

/-- Every point of each cone before the final filling has positive gauge. -/
theorem support_pos {n : ℕ} (hn : n ≤ 10) {l : List X}
    (hl : Chains.Support turn apex (pole (-1) (-1)) (pole 1 (-1)) (pole 1 1) (pole (-1) 1) n l)
    {x : X} (hx : x ∈ convexHull ℝ {y | y ∈ apex n :: l}) : 0 < gauge x :=
  (ConeGeometry.good_cone hn hl.length (ConeGeometry.good_support (by omega) hl) hx).pos

end GraphPuzzles.UnitFlows
