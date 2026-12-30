module

public import GraphPuzzles.UnitFlows.Cob
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# The mod-five cochains for a cyclic labelling

The two operators here are the difference of successive translates and the sum
of the five translates. On a simplex with at least three distinct labels the
phase distinguishes the five translates. This gives explicit primitives for
both operators. Only the cardinality bound on admissible label sets is needed
to make the last coboundary vanish.
-/

namespace GraphPuzzles.UnitFlows

variable {X : Type} {f : Co X}

/-- Swapping two consecutive vertices reverses the sign. -/
def IsAlt (f : Co X) : Prop := ∀ (p : List X) (x y : X) (q : List X),
  f (p ++ x :: y :: q) = - f (p ++ y :: x :: q)

namespace IsAlt

theorem cons (hf : IsAlt f) (x : X) : IsAlt (fun q => f (x :: q)) :=
  fun p y z q => hf (x :: p) y z q

private theorem cob_neg (f : Co X) (l : List X) :
    cob (fun q => -f q) l = -cob f l := by
  induction l generalizing f with
  | nil => simp [cob]
  | cons x l ih => simp only [cob, ih, neg_sub_neg, neg_sub]

theorem cob_alt (hf : IsAlt f) : IsAlt (cob f) := by
  intro p x y q
  induction p generalizing f with
  | nil =>
    have e : (fun l => f (x :: y :: l)) = fun l => -f (y :: x :: l) :=
      funext fun l => hf [] x y l
    simp only [List.nil_append, cob, e, cob_neg]
    abel
  | cons a p ih =>
    simp only [List.cons_append, cob, hf p x y q, ih (hf.cons a)]
    abel

private theorem zero_of_mem (hf : IsAlt f) {x : X} {l : List X} (h : x ∈ l) :
    f (x :: l) = 0 := by
  induction l generalizing f with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · have he : f (x :: x :: l) = -f (x :: x :: l) := hf [] x x l
      exact (by decide : ∀ a : K, a = -a → a = 0) _ he
    · have he : f (x :: y :: l) = -f (y :: x :: l) := hf [] x y l
      exact he.trans (by simpa only [neg_zero] using congrArg Neg.neg (ih (hf.cons y) h))

theorem zero_of_dup (hf : IsAlt f) {l : List X} (h : ¬ l.Nodup) : f l = 0 := by
  induction l generalizing f with
  | nil => simp at h
  | cons x l ih =>
    by_cases hx : x ∈ l
    · exact hf.zero_of_mem hx
    exact ih (hf.cons x) (fun hd => h (List.nodup_cons.mpr ⟨hx, hd⟩))

end IsAlt

variable [DecidableEq X]

/-- Signed count of the directed edge from u to v. -/
def edgeCo (u v : X) : Co X
  | [x, y] => (if x = u ∧ y = v then 1 else 0) - (if x = v ∧ y = u then 1 else 0)
  | _ => 0

theorem edgeCo_alt (u v : X) : IsAlt (edgeCo u v) := by
  intro p x y q
  match p, q with
  | [], [] => simp [edgeCo, and_comm]
  | [], _ :: _ => simp [edgeCo]
  | [_], _ => simp [edgeCo]
  | _ :: _ :: _, _ => simp [edgeCo]

namespace CochainData

variable (C : CochainData X)

theorem rot_injective : Function.Injective C.rot := by
  intro x y e
  have h := congrArg (fun z => C.rot (C.rot (C.rot (C.rot z)))) e
  simpa only [C.rot5] using h

theorem edgeCo_rot {u v : X} (hu : C.rot u = u) (hv : C.rot v = v) (l : List X) :
    edgeCo u v (l.map C.rot) = edgeCo u v l := by
  have hu' : ∀ x, C.rot x = u ↔ x = u :=
    fun x => ⟨fun h => C.rot_injective (h.trans hu.symm), fun e => e ▸ hu⟩
  have hv' : ∀ x, C.rot x = v ↔ x = v :=
    fun x => ⟨fun h => C.rot_injective (h.trans hv.symm), fun e => e ▸ hv⟩
  match l with
  | [] | [_] | _ :: _ :: _ :: _ => rfl
  | [x, y] => simp only [List.map_cons, List.map_nil, edgeCo, hu', hv']

/-- Pullback along the cyclic action. -/
def shift (f : Co X) : Co X := fun l => f (l.map C.rot)

/-- Difference between the next translate and the given cochain. -/
def delta (f : Co X) : Co X := fun l => C.shift f l - f l

/-- The sum over the orbit, with multiplicity. -/
def transfer (f : Co X) : Co X := fun l => f l + C.shift f l + C.shift (C.shift f) l +
  C.shift (C.shift (C.shift f)) l + C.shift (C.shift (C.shift (C.shift f))) l

private theorem cob_shift (f : Co X) (l : List X) :
    cob (C.shift f) l = C.shift (cob f) l := (cob_map C.rot f l).symm

theorem cob_delta (f : Co X) (l : List X) : cob (C.delta f) l = C.delta (cob f) l := by
  unfold delta
  rw [cob_minus, C.cob_shift]

theorem cob_transfer (f : Co X) (l : List X) :
    cob (C.transfer f) l = C.transfer (cob f) l := by
  unfold transfer
  have hc (q : Co X) : cob (C.shift q) = C.shift (cob q) := funext (C.cob_shift q)
  simp only [cob_add, hc]

private theorem map_finset (l : List X) :
    (l.map C.rot).toFinset = l.toFinset.image C.rot := by
  ext x
  simp only [List.mem_toFinset, Finset.mem_image, List.mem_map]

private theorem good_map {l : List X} (hg : C.good l.toFinset) :
    C.good (l.map C.rot).toFinset := (C.map_finset l).symm ▸ C.stable hg

private theorem phase_map {l : List X} (hg : C.good l.toFinset)
    (hd : l.Nodup) (hl : 3 ≤ l.length) :
    C.phase (l.map C.rot).toFinset = C.phase l.toFinset + 1 := by
  rw [C.map_finset, C.phase_rot hg ((List.toFinset_card_of_nodup hd).symm ▸ hl)]

/-- Negative sum from the current phase up to (but excluding) phase zero. -/
def partialSum (t a b c d : K) : K :=
  if t = 0 then 0 else if t = 1 then -(a + b + c + d)
  else if t = 2 then -(a + b + c) else if t = 3 then -(a + b) else -a

private theorem phases (t : K) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 :=
  (by decide : ∀ t : K, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) t

private theorem partialSum_step (t a b c d e : K) (h : a + b + c + d + e = 0) :
    partialSum (t + 1) b c d e - partialSum t a b c d = a := by
  rcases phases t with rfl | rfl | rfl | rfl | rfl
  · simp +decide [partialSum]
    rw [← sub_eq_zero, ← neg_eq_zero]
    abel_nf at h ⊢
    exact h
  all_goals simp +decide [partialSum]

def liftDelta (f : Co X) : Co X := fun l =>
  partialSum (C.phase l.toFinset) (f l) (C.shift f l)
    (C.shift (C.shift f) l) (C.shift (C.shift (C.shift f)) l)

def liftTransfer (f : Co X) : Co X := fun l =>
  if C.phase l.toFinset = 0 then f l else 0

private theorem shift_alt (hf : IsAlt f) : IsAlt (C.shift f) := by
  intro p x y q
  simp only [shift, List.map_append, List.map_cons, hf (p.map C.rot) (C.rot x) (C.rot y)]

private theorem liftDelta_alt (hf : IsAlt f) : IsAlt (C.liftDelta f) := by
  intro p x y q
  have h1 := C.shift_alt hf
  have h2 := C.shift_alt h1
  have h3 := C.shift_alt h2
  have e : (p ++ x :: y :: q).toFinset = (p ++ y :: x :: q).toFinset := by
    simp only [List.toFinset_append, List.toFinset_cons, Finset.insert_comm x y]
  simp only [liftDelta, e, hf p x y q, h1 p x y q, h2 p x y q, h3 p x y q]
  unfold partialSum
  split_ifs <;> abel

private theorem liftTransfer_alt (hf : IsAlt f) : IsAlt (C.liftTransfer f) := by
  intro p x y q
  have e : (p ++ x :: y :: q).toFinset = (p ++ y :: x :: q).toFinset := by
    simp only [List.toFinset_append, List.toFinset_cons, Finset.insert_comm x y]
  simp only [liftTransfer, e, hf p x y q]
  split <;> simp

private theorem delta_lift (hf : IsAlt f) {l : List X} (hg : C.good l.toFinset)
    (hl : 3 ≤ l.length) (h : C.transfer f l = 0) : C.delta (C.liftDelta f) l = f l := by
  by_cases hd : l.Nodup
  · simp only [delta, shift, liftDelta, C.phase_map hg hd hl]
    exact partialSum_step _ _ _ _ _ _ h
  have ha := C.liftDelta_alt hf
  simp only [delta, (C.shift_alt ha).zero_of_dup hd, ha.zero_of_dup hd, hf.zero_of_dup hd,
    sub_zero]

private theorem cyclic_sum (t a : K) :
    (if t = 0 then a else 0) + (if t+1 = 0 then a else 0) +
      (if t+1+1 = 0 then a else 0) + (if t+1+1+1 = 0 then a else 0) +
      (if t+1+1+1+1 = 0 then a else 0) = a := by
  rcases phases t with rfl | rfl | rfl | rfl | rfl <;> simp +decide

private theorem transfer_lift (hf : IsAlt f) {l : List X} (hg : C.good l.toFinset)
    (hl : 3 ≤ l.length)
    (h : ∀ q : List X, q.length = l.length → C.good q.toFinset → C.delta f q = 0) :
    C.transfer (C.liftTransfer f) l = f l := by
  by_cases hd : l.Nodup
  · have e (q : List X) (hq : q.length = l.length) (hu : C.good q.toFinset) :
        f (q.map C.rot) = f q := sub_eq_zero.mp (h q hq hu)
    have hg₁ := C.good_map hg
    have hg₂ := C.good_map hg₁
    have hg₃ := C.good_map hg₂
    have hd₁ := hd.map C.rot_injective
    have hd₂ := hd₁.map C.rot_injective
    have hd₃ := hd₂.map C.rot_injective
    simp only [transfer, shift, liftTransfer, C.phase_map hg hd hl, C.phase_map hg₁ hd₁
      (by simpa using hl), C.phase_map hg₂ hd₂ (by simpa using hl),
      C.phase_map hg₃ hd₃ (by simpa using hl), e _ rfl hg, e _ (by simp) hg₁,
      e _ (by simp) hg₂, e _ (by simp) hg₃]
    exact cyclic_sum _ _
  have h0 := C.liftTransfer_alt hf
  have h1 := C.shift_alt h0
  have h2 := C.shift_alt h1
  have h3 := C.shift_alt h2
  have h4 := C.shift_alt h3
  simp only [transfer, h0.zero_of_dup hd, h1.zero_of_dup hd, h2.zero_of_dup hd,
    h3.zero_of_dup hd, h4.zero_of_dup hd, hf.zero_of_dup hd, add_zero]

/-- Starting with the invariant edge cochain in dimension one, successively
lift the coboundary through the difference and the sum of translates. -/
def ladder (f : Co X) : ℕ → Co X
  | 0 => f
  | n+1 => if n = 0 then f else
      if n % 2 = 1 then C.liftDelta (cob (ladder f n))
      else C.liftTransfer (cob (ladder f n))

theorem ladder_one (f : Co X) : C.ladder f 1 = f := by simp [ladder]

private theorem ladder_next (f : Co X) (n : ℕ) :
    C.ladder f (n+1+1) =
      (if (n+1) % 2 = 1 then C.liftDelta (cob (C.ladder f (n+1)))
       else C.liftTransfer (cob (C.ladder f (n+1)))) := by
  rw [ladder, ite_eq_right (Nat.succ_ne_zero n)]

theorem ladder_alt (hf : IsAlt f) (n : ℕ) : IsAlt (C.ladder f n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [ladder]
    split
    · exact hf
    split
    · exact C.liftDelta_alt ih.cob_alt
    exact C.liftTransfer_alt ih.cob_alt

private theorem transfer_zero (hinv : ∀ l, f (l.map C.rot) = f l) (l : List X) :
    C.transfer (cob f) l = 0 := by
  have he : C.shift (cob f) = cob f := by
    have e : C.shift f = f := funext hinv
    exact funext fun q => by rw [← C.cob_shift, e]
  simp only [transfer, he]
  exact (by decide : ∀ a : K, a + a + a + a + a = 0) _

private theorem good_subset {t l : List X} (hs : t ⊆ l) (hg : C.good l.toFinset) :
    C.good t.toFinset :=
  C.sub (fun _ h => List.mem_toFinset.mpr (hs (List.mem_toFinset.mp h))) hg

/-- The cochain identity on every admissible simplex in the given dimension. -/
theorem ladder_step (hf : IsAlt f) (hinv : ∀ l, f (l.map C.rot) = f l)
    {n : ℕ} (hn : 1 ≤ n) {l : List X} (hl : l.length = n + 2) (hg : C.good l.toFinset) :
    cob (C.ladder f n) l = (if n % 2 = 1 then C.delta (C.ladder f (n+1)) l
      else C.transfer (C.ladder f (n+1)) l) := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    have ha := (C.ladder_alt hf (n+1)).cob_alt
    rw [C.ladder_next]
    by_cases ho : (n+1) % 2 = 1
    · rw [ite_eq_left ho, ite_eq_left ho]
      symm
      apply C.delta_lift ha hg (by omega)
      by_cases hz : n = 0
      · subst n
        rw [C.ladder_one]
        exact C.transfer_zero hinv l
      rw [← C.cob_transfer, ← cob_cob (C.ladder f n) l]
      apply cob_congr_faces
      intro t ht hs
      exact ((ih (by omega) (l := t) (by omega) (C.good_subset hs hg)).trans
        (ite_eq_right (by omega))).symm
    · rw [ite_eq_right ho, ite_eq_right ho]
      symm
      apply C.transfer_lift ha hg (by omega)
      intro q hq hu
      rw [← C.cob_delta, ← cob_cob (C.ladder f n) q]
      apply cob_congr_faces
      intro t ht hs
      exact ((ih (by omega) (l := t) (by omega) (C.good_subset hs hu)).trans
        (ite_eq_left (by omega))).symm

/-- A list of thirteen vertices in an admissible set must repeat a vertex. -/
theorem ladder_top (hf : IsAlt f) {l : List X} (hl : l.length = 13) (hg : C.good l.toFinset) :
    cob (C.ladder f 11) l = 0 := by
  apply (C.ladder_alt hf 11).cob_alt.zero_of_dup
  intro hd
  have hc := C.card hg
  rw [List.toFinset_card_of_nodup hd, hl] at hc
  omega

end CochainData

end GraphPuzzles.UnitFlows
