module

public import GraphPuzzles.UnitFlows.Target
public import GraphPuzzles.UnitFlows.Cob
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# A cyclic labelling of the punctured target

A label records a maximizing linear functional. The signed constant modes
give two pairs of fixed labels. Each list of deviations has sum zero and
hence contributes at most four maximizers. Among the five projections of
a nonzero complex vector at most two can tie for first place. Thus at most
twelve labels can occur near any nonzero point. We choose ties equivariantly
by choosing one representative of each orbit of finite label sets.
-/

noncomputable section

namespace GraphPuzzles.UnitFlows

open Filter Finset Topology

namespace Labelling

def shift (k : Fin 5) : Label → Label
  | .inl x => .inl x
  | .inr (i, j) => .inr (i, j - 2 * k)

@[simp] lemma shift_zero (x : Label) : shift 0 x = x := by
  rcases x with x | ⟨i,j⟩ <;> simp [shift]

lemma shift_add (a b : Fin 5) (x : Label) :
    shift (a + b) x = shift a (shift b x) := by
  rcases x with x | ⟨i,j⟩
  · rfl
  simp only [shift, mul_add, sub_sub, add_comm (2 * b)]

def move (k : Fin 5) (s : Finset Label) := s.image (shift k)

@[simp] lemma move_zero (s : Finset Label) : move 0 s = s := by
  simp [move, show shift 0 = id from funext shift_zero]

lemma move_add (a b : Fin 5) (s : Finset Label) :
    move (a + b) s = move a (move b s) := by
  simp only [move, image_image, Function.comp_def, show shift (a + b) =
    (fun x => shift a (shift b x)) from funext (shift_add _ _)]

def orbit (s : Finset Label) := Set.range (fun k : Fin 5 => move k s)

lemma orbit_move (s : Finset Label) (k : Fin 5) : orbit (move k s) = orbit s := by
  ext t
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i + k, move_add _ _ _⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i - k, by dsimp only; rw [← move_add, sub_add_cancel]⟩

def base (s : Finset Label) : Finset Label :=
  Classical.choose (show ∃ t, t ∈ orbit s from ⟨s, 0, move_zero s⟩)

lemma base_move (s : Finset Label) (k : Fin 5) : base (move k s) = base s := by
  unfold base
  simp only [orbit_move]

lemma from_base (s : Finset Label) : ∃ k, move k (base s) = s := by
  have h : base s ∈ orbit s :=
    Classical.choose_spec (show ∃ t, t ∈ orbit s from ⟨s, 0, move_zero s⟩)
  obtain ⟨i, hi⟩ := h
  exact ⟨-i, by rw [← hi, ← move_add, neg_add_cancel, move_zero]⟩

def phase (s : Finset Label) := Classical.choose (from_base s)

lemma phase_spec (s : Finset Label) : move (phase s) (base s) = s :=
  Classical.choose_spec (from_base s)

lemma stabilized {s : Finset Label} {k : Fin 5} (hk : k ≠ 0)
    (h : move k s = s) : ∀ j, move j s = s := by
  intro j
  have hgen : ∀ a : Fin 5, a ≠ 0 → ∀ b : Fin 5, b = 0 ∨ b = a ∨ b = a+a ∨
      b = a+(a+a) ∨ b = a+(a+(a+a)) := by decide
  rcases hgen k hk j with rfl|rfl|rfl|rfl|rfl <;> simp only [move_add, h, move_zero]

lemma phase_move {s : Finset Label} (hs : move 1 s ≠ s) :
    phase (move 1 s) = phase s + 1 := by
  have h : move (phase (move 1 s) - (phase s + 1)) (move 1 s) = move 1 s := by
    conv_lhs =>
      arg 2
      arg 2
      rw [← phase_spec s]
    rw [← move_add 1, add_comm 1, ← move_add, sub_add_cancel, ← base_move s 1, phase_spec]
  by_contra hne
  have hi := stabilized (sub_ne_zero.mpr hne) h (-1)
  rw [← move_add, neg_add_cancel, move_zero] at hi
  exact hs hi.symm

def first (s : Finset Label) : Label :=
  if h : s.Nonempty then Classical.choose h else .inl (true, true)

def pick (s : Finset Label) : Label := shift (phase s) (first (base s))

lemma pick_mem {s : Finset Label} (hs : s.Nonempty) : pick s ∈ s := by
  have hb : (base s).Nonempty := by
    rw [← phase_spec s, move, image_nonempty] at hs
    exact hs
  have h : first (base s) ∈ base s := by
    rw [first, dite_eq_left hb]
    exact Classical.choose_spec hb
  have ht : pick s ∈ move (phase s) (base s) := mem_image_of_mem _ h
  rwa [phase_spec] at ht

lemma pick_move {s : Finset Label} (hs : move 1 s ≠ s) :
    pick (move 1 s) = shift 1 (pick s) := by
  rw [pick, pick, phase_move hs, add_comm, shift_add, base_move]

def total (x : Fin 5 → ℝ) := ∑ j, x j
def dev (x : Fin 5 → ℝ) (i : Fin 5) := 5 * x i - total x
def proj (m : ℂ) (i : Fin 5) := (regular (-i) * m).re

lemma sum_dev (x : Fin 5 → ℝ) : ∑ i, dev x i = 0 := by
  simp [dev, sum_sub_distrib, ← mul_sum, total]

lemma sum_proj (m : ℂ) : ∑ i, proj m i = 0 := by
  have h : (∑ j, regular (-j)) = 0 :=
    (Equiv.sum_comp (Equiv.neg (Fin 5)) regular).trans sum_regular
  unfold proj
  rw [← Complex.re_sum, ← sum_mul, h, zero_mul, Complex.zero_re]

lemma two_proj {m : ℂ} (hm : m ≠ 0) (i j : Fin 5) (hne : i ≠ j)
    (h : proj m i = proj m j) :
    (regular (-i) * m).im = -(regular (-j) * m).im := by
  have hnorm : ‖regular (-i) * m‖ ^ 2 = ‖regular (-j) * m‖ ^ 2 := by simp
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hnorm
  unfold proj at h
  rw [h, add_right_inj] at hnorm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [sq] using hnorm) with he|he
  · exact False.elim (hne (neg_injective (regular_injective
      (mul_right_cancel₀ hm (Complex.ext h he)))))
  · exact he

lemma proj_eq_limit {m : ℂ} (hm : m ≠ 0) {s : Finset (Fin 5)}
    (he : ∀ i ∈ s, ∀ j ∈ s, proj m i = proj m j) : s.card ≤ 2 := by
  by_contra! h
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp h
  have hi' := two_proj hm i j hij (he i hi j hj)
  have hi'' := two_proj hm i k hik (he i hi k hk)
  exact hjk (neg_injective (regular_injective (mul_right_cancel₀ hm
    (Complex.ext (he j hj k hk) (neg_injective (hi'.symm.trans hi''))))))

lemma proj_nonzero {m : ℂ} (h : ∀ i, proj m i ≤ 0) : m = 0 := by
  have he := (Finset.sum_eq_zero_iff_of_nonpos (s := univ) (fun i _ => h i)).mp (sum_proj m)
  by_contra hm
  have hc := proj_eq_limit hm (s := univ)
    (fun i hi j hj => (he i hi).trans (he j hj).symm)
  simp at hc

def row (y : Y) (i : Bool) := if i then y.2.1 else y.2.2

def score (y : Y) : Label → ℝ
  | .inl (i, j) => (if j then 1 else -1) * total (row y i)
  | .inr (i, j) => if i = 0 then dev y.2.1 j else
      if i = 1 then dev y.2.2 j else proj y.1 j

lemma score_continuous (l : Label) : Continuous (fun y => score y l) := by
  rcases l with ⟨i,j⟩ | ⟨i,j⟩
  · cases i <;> cases j <;> simp only [score, row, total, ite_true, Bool.false_eq_true,
      ite_false] <;> fun_prop
  · simp only [score, dev, total, proj]
    split_ifs <;> fun_prop

lemma total_turn (x : Fin 5 → ℝ) : total (fun i => x (i + 2)) = total x :=
  Equiv.sum_comp (Equiv.addRight (2 : Fin 5)) x

lemma dev_turn (x : Fin 5 → ℝ) (j : Fin 5) :
    dev (fun i => x (i + 2)) (j - 2) = dev x j := by
  rw [dev, dev, total_turn, sub_add_cancel]

lemma proj_turn (m : ℂ) (j : Fin 5) :
    proj ((ω ^ 2)⁻¹ * m) (j - 2) = proj m j := by
  have hj : -(j - 2) = -j + 2 := by rw [sub_eq_add_neg, neg_add, neg_neg]
  unfold proj
  rw [hj, regular_add, regular_two, mul_assoc,
    mul_inv_cancel_left₀ (pow_ne_zero _ ω_ne_zero)]

lemma score_turn (y : Y) (l : Label) : score (turnY y) (shift 1 l) = score y l := by
  rcases l with ⟨i,j⟩ | ⟨i,j⟩
  · cases i <;> simp [score, shift, row, turnY, total_turn]
  · simp only [score, shift, mul_one, turnY, dev_turn, proj_turn]

lemma row_nonpos {y : Y} (h : ∀ l, score y l ≤ 0) (i : Bool) :
    row y i = 0 := by
  have ht : total (row y i) = 0 := by
    have hp := h (.inl (i, true))
    have hn := h (.inl (i, false))
    simp only [score, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul] at hp hn
    exact le_antisymm hp (neg_nonpos.mp hn)
  have hu (j) : dev (row y i) j ≤ 0 := by
    cases i
    · simpa [score, row] using h (.inr (1,j))
    · simpa [score, row] using h (.inr (0,j))
  have hf (j) : row y i j ≤ 0 := by
    have hj := hu j
    rw [dev, ht] at hj
    linarith
  funext j
  exact (Finset.sum_eq_zero_iff_of_nonpos (s := univ) (fun j _ => hf j)).mp ht j (mem_univ _)

lemma nonpos {y : Y} (h : ∀ l, score y l ≤ 0) : y = 0 := by
  refine Prod.ext (proj_nonzero fun j => ?_) (Prod.ext (row_nonpos h true) (row_nonpos h false))
  simpa [score] using h (.inr (2,j))

def maxima (y : Y) : Finset Label :=
  univ.filter fun l => ∀ k, score y k ≤ score y l

lemma mem_maxima {l : Label} {y : Y} : l ∈ maxima y ↔ ∀ k, score y k ≤ score y l := by
  simp [maxima]

lemma maxima_nonempty (y : Y) : (maxima y).Nonempty := by
  obtain ⟨l, _, hl⟩ := exists_max_image univ (score y) univ_nonempty
  exact ⟨l, mem_maxima.mpr (fun k => hl k (mem_univ _))⟩

lemma score_pos {y : Y} (hy : y ≠ 0) {l : Label} (hl : l ∈ maxima y) :
    0 < score y l :=
  lt_of_not_ge fun h => hy (nonpos fun k => (mem_maxima.mp hl k).trans h)

lemma turn_nonzero {y : Y} (hy : y ≠ 0) : turnY y ≠ 0 := by
  intro he
  apply hy
  apply nonpos
  intro l
  rw [← score_turn, he]
  rcases shift 1 l with ⟨i,j⟩ | ⟨i,j⟩
  · cases i <;> simp [score, row, total]
  · simp [score, proj, dev, total]

lemma maxima_turn (y : Y) : maxima (turnY y) = move 1 (maxima y) := by
  ext l
  have hi := shift_add 1 (-1) l
  rw [add_neg_cancel, shift_zero] at hi
  constructor
  · intro hl
    refine mem_image.mpr ⟨shift (-1) l, mem_maxima.mpr ?_, hi.symm⟩
    intro k
    rw [← score_turn y k, ← score_turn y (shift (-1) l), ← hi]
    exact mem_maxima.mp hl _
  · intro hl
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
    refine mem_maxima.mpr fun j => ?_
    have hj := shift_add 1 (-1) j
    rw [add_neg_cancel, shift_zero] at hj
    rw [score_turn y k, hj, score_turn]
    exact mem_maxima.mp hk _

def Good (s : Finset Label) : Prop := ∃ y ≠ 0, s ⊆ maxima y

lemma good_move {s : Finset Label} (hs : Good s) : Good (move 1 s) := by
  obtain ⟨y,hy,h⟩ := hs
  exact ⟨turnY y, turn_nonzero hy, by rw [maxima_turn]; exact Finset.image_mono _ h⟩

def signs (s : Finset Label) (i : Bool) : Finset Bool :=
  univ.filter fun j => Sum.inl (i,j) ∈ s

def block (s : Finset Label) (i : Fin 3) : Finset (Fin 5) :=
  univ.filter fun j => Sum.inr (i,j) ∈ s

lemma signs_le {s : Finset Label} (hs : Good s) (i : Bool) : (signs s i).card ≤ 1 := by
  obtain ⟨y,hy,h⟩ := hs
  apply card_le_one.mpr
  intro a ha b hb
  have ha' := score_pos hy (h (mem_filter.mp ha).2)
  have hb' := score_pos hy (h (mem_filter.mp hb).2)
  cases a <;> cases b <;> simp [score] at ha' hb' ⊢ <;> linarith

lemma sum_block (y : Y) (i : Fin 3) : ∑ j : Fin 5, score y (.inr (i,j)) = 0 := by
  simp only [score]
  split_ifs <;> first | apply sum_dev | apply sum_proj

lemma block_lt {s : Finset Label} (hs : Good s) (i : Fin 3) :
    (block s i).card < 5 := by
  obtain ⟨y,hy,h⟩ := hs
  have hn : block s i ≠ univ := by
    intro hu
    have hp : 0 < ∑ j : Fin 5, score y (.inr (i,j)) := by
      refine sum_pos (fun j hj => score_pos hy (h ?_)) univ_nonempty
      exact (mem_filter.mp (show j ∈ block s i by rw [hu]; exact hj)).2
    rw [sum_block] at hp
    exact lt_irrefl _ hp
  simpa using card_lt_card (ssubset_univ_iff.mpr hn)

lemma block_two {s : Finset Label} (hs : Good s) : (block s 2).card ≤ 2 := by
  obtain ⟨y,hy,h⟩ := hs
  have hmem {j : Fin 5} (hj : j ∈ block s 2) : Sum.inr (2,j) ∈ maxima y :=
    h (mem_filter.mp hj).2
  by_cases hm : y.1 = 0
  · by_contra! hlt
    obtain ⟨j,hj⟩ := card_pos.mp (lt_trans (by decide : 0 < 2) hlt)
    have hp := score_pos hy (hmem hj)
    simp [score, proj, hm] at hp
  apply proj_eq_limit hm
  intro i hi j hj
  have he := le_antisymm (mem_maxima.mp (hmem hj) (.inr (2,i)))
    (mem_maxima.mp (hmem hi) (.inr (2,j)))
  simpa [score] using he

def fixedPart (s : Finset Label) :=
  (signs s true).image (fun j => Sum.inl (true,j) : Bool → Label) ∪
    (signs s false).image (fun j => Sum.inl (false,j) : Bool → Label)

def freePart (s : Finset Label) (i : Fin 3) :=
  (block s i).image (fun j => Sum.inr (i,j) : Fin 5 → Label)

lemma fixed_mem {s : Finset Label} {i j : Bool} (h : Sum.inl (i,j) ∈ s) :
    Sum.inl (i,j) ∈ fixedPart s := by
  cases i
  · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ j,h⟩))
  · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ j,h⟩))

lemma fixed_card {s : Finset Label} (hs : Good s) : (fixedPart s).card ≤ 2 :=
  (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (signs_le hs true))
    (card_image_le.trans (signs_le hs false)))

lemma good_card {s : Finset Label} (hs : Good s) : s.card ≤ 12 := by
  have h : s ⊆ fixedPart s ∪ freePart s 0 ∪ freePart s 1 ∪ freePart s 2 := by
    rintro (⟨i,j⟩|⟨i,j⟩) hl
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (fixed_mem hl)))
    · have hf : Sum.inr (i,j) ∈ freePart s i :=
        mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ j,hl⟩)
      fin_cases i
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hf))
      · exact mem_union_left _ (mem_union_right _ hf)
      · exact mem_union_right _ hf
  have h0 : (freePart s 0).card ≤ 4 := card_image_le.trans (Nat.le_of_lt_succ (block_lt hs 0))
  have h1 : (freePart s 1).card ≤ 4 := card_image_le.trans (Nat.le_of_lt_succ (block_lt hs 1))
  have h2 : (freePart s 2).card ≤ 2 := card_image_le.trans (block_two hs)
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (fixed_card hs) h0)) h1)) h2))

lemma no_free {s : Finset Label} (hs : Good s) (he : move 1 s = s)
    (i : Fin 3) (j : Fin 5) : Sum.inr (i,j) ∉ s := by
  intro hf
  have hu : block s i = univ := by
    apply eq_univ_of_forall
    intro l
    have hgen : ∀ j l : Fin 5, ∃ k : Fin 5, j - 2*k = l := by decide
    obtain ⟨k,rfl⟩ := hgen j l
    have hm : shift k (.inr (i,j)) ∈ move k s := mem_image_of_mem _ hf
    rw [stabilized (by decide : (1 : Fin 5) ≠ 0) he k] at hm
    exact mem_filter.mpr ⟨mem_univ _,hm⟩
  have hlt := block_lt hs i
  simp [hu] at hlt

lemma good_nonstable {s : Finset Label} (hs : Good s) (hc : 3 ≤ s.card) : move 1 s ≠ s := by
  intro he
  have hsub : s ⊆ fixedPart s := by
    rintro (⟨i,j⟩|⟨i,j⟩) hl
    · exact fixed_mem hl
    · exact False.elim (no_free hs he _ _ hl)
  exact (by decide : ¬ 3 ≤ 2) (hc.trans ((card_le_card hsub).trans (fixed_card hs)))

lemma maxima_nhds (y : Y) : ∀ᶠ z in 𝓝 y, maxima z ⊆ maxima y := by
  have h (l : Label) : ∀ᶠ z in 𝓝 y, l ∈ maxima z → l ∈ maxima y := by
    by_cases hl : l ∈ maxima y
    · exact Eventually.of_forall (fun _ _ => hl)
    rw [mem_maxima] at hl
    push Not at hl
    obtain ⟨k,hk⟩ := hl
    have e : ∀ᶠ z in 𝓝 y, score z l < score z k :=
      (score_continuous l).continuousAt.eventually_lt (score_continuous k).continuousAt hk
    exact e.mono fun _ hz hl' => False.elim ((not_le.mpr hz) (mem_maxima.mp hl' _))
  exact (eventually_all.mpr h).mono fun _ hz _ => hz _

end Labelling

open Labelling

def labelData : CochainData Label where
  rot := shift 1
  rot5 := by
    intro x
    simp only [← shift_add, show (1 : Fin 5) + (1 + (1 + (1 + 1))) = 0 by decide, shift_zero]
  good := Good
  sub := by
    rintro _ _ h ⟨y,hy,h'⟩
    exact ⟨y,hy,h.trans h'⟩
  stable := good_move
  card := good_card
  phase := phase
  phase_rot := fun hs hc => phase_move (good_nonstable hs hc)

@[simp] lemma labelData_rot_fixed (i j : Bool) :
    labelData.rot (.inl (i,j)) = .inl (i,j) := rfl

@[simp] lemma labelData_rot_free (i : Fin 3) (j : Fin 5) :
    labelData.rot (.inr (i,j)) = .inr (i,j - 2) := by
  simp [labelData, shift]

lemma labelData_sign {s : Finset Label} (hs : labelData.good s)
    {i j k : Bool} (hj : Sum.inl (i,j) ∈ s) (hk : Sum.inl (i,k) ∈ s) : j = k :=
  card_le_one.mp (signs_le hs i) _ (mem_filter.mpr ⟨mem_univ _,hj⟩) _
    (mem_filter.mpr ⟨mem_univ _,hk⟩)

open Classical in
def lab (y : Y) : Label := if y = 0 then .inl (true,true) else pick (maxima y)

lemma lab_mem {y : Y} (hy : y ≠ 0) : lab y ∈ maxima y := by
  rw [lab, ite_eq_right hy]
  exact pick_mem (maxima_nonempty y)

lemma lab_rot (y : Y) : lab (turnY y) = labelData.rot (lab y) := by
  by_cases hy : y = 0
  · have h0 : turnY 0 = 0 := by simp [turnY, funext_iff]
    rw [hy, h0, lab, ite_eq_left rfl, labelData_rot_fixed]
  have hu := turn_nonzero hy
  rw [lab, lab, ite_eq_right hu, ite_eq_right hy, maxima_turn]
  by_cases hs : move 1 (maxima y) = maxima y
  · rw [hs]
    have hp := pick_mem (maxima_nonempty y)
    cases he : pick (maxima y) with
    | inl ij => exact (labelData_rot_fixed ij.1 ij.2).symm
    | inr ij =>
      rw [he] at hp
      exact False.elim (no_free ⟨y,hy,Subset.rfl⟩ hs ij.1 ij.2 hp)
  · exact pick_move hs

lemma lab_nhds (y : Y) (hy : y ≠ 0) :
    ∃ s, labelData.good s ∧ ∀ᶠ z in 𝓝 y, lab z ∈ s := by
  refine ⟨maxima y, ⟨y,hy,Subset.rfl⟩, ?_⟩
  filter_upwards [maxima_nhds y, isOpen_ne.mem_nhds hy] with z hz hn
  exact hz (lab_mem hn)

lemma lab_fixed (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ i j : Bool, lab (0, fun _ => a, fun _ => b) = Sum.inl (i,j) ∧
      0 < (if j then 1 else -1 : ℝ) * (if i then a else b) := by
  let y : Y := (0, fun _ => a, fun _ => b)
  have hy : y ≠ 0 := by
    intro he
    rcases h with ha|hb
    · exact ha (congrArg (fun z : Y => z.2.1 0) he)
    · exact hb (congrArg (fun z : Y => z.2.2 0) he)
  have hp := score_pos hy (lab_mem hy)
  rcases he : lab y with ⟨i,j⟩|⟨i,j⟩
  · refine ⟨i,j,rfl,?_⟩
    rw [he] at hp
    cases i <;> cases j <;> simp [y, score, total, row] at hp ⊢ <;> linarith
  · rw [he] at hp
    simp [y, score, dev, total, proj] at hp

end GraphPuzzles.UnitFlows
