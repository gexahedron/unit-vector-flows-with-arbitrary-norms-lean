module

public import GraphPuzzles.VectorFlows.BrassGeometry
import Mathlib.SetTheory.Cardinal.Order

@[expose] public section

/-!
# Colouring the unit-distance graph of the circle

The two triples of an ordinary unit hexagon get opposite colours. When
several hexagons meet, we mark the exceptional vectors in a triple.
Two paired exceptional vectors determine the same set of marks by the
supporting-line argument. Thus this set gives consistent colours on
all triples through an exceptional direction.
-/

noncomputable section

namespace GraphPuzzles.VectorFlows

namespace Brass

variable {X : Type*} [NormedAddCommGroup X] {x y z : X}

theorem Exceptional.neg (hx : Exceptional x) : Exceptional (-x) := by
  obtain ⟨y,z,p,q,h₁,h₂⟩ := hx
  refine ⟨-y, -z, p.neg, q.neg, fun he => h₁ (neg_injective he), ?_⟩
  intro h
  apply h₂
  apply neg_injective
  rw [h]
  abel

private def patch (x : X) : Set X := {z | z = x ∨ Paired x z}

private theorem patch_sub (p : Paired x y) (hx : ¬ Exceptional x) :
    patch x ⊆ patch y := by
  rintro z (rfl | h)
  · exact Or.inr p.symm
  rcases p.ordinary hx h with rfl | e
  · exact Or.inl rfl
  · exact Or.inr (by rw [e, add_comm x]; exact p.symm.third)

private def marks (x : X) : Set X := {z | z ∈ patch x ∧ Exceptional z}

private def selectMarks (P : Set X) : Set X := by
  classical
  exact if h : ∃ z ∈ P, Exceptional z then marks h.choose else P

private def label (x : X) : Set X := selectMarks (patch x)

variable [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hX : Module.finrank ℝ X = 2) (hn : ¬ SquarePlane X)

include hX hn

private theorem marks_sub (hx : Exceptional x) (hy : Exceptional y) (p : Paired x y) :
    marks x ⊆ marks y := by
  rintro z ⟨h,hz⟩
  refine ⟨?_, hz⟩
  rcases h with rfl | q
  · exact Or.inr p.symm
  exact Or.inl (unique_exceptional hX hn hx p q hy hz)

private theorem marks_eq (hx : Exceptional x) (hy : Exceptional y) (p : Paired x y) :
    marks x = marks y :=
  Set.Subset.antisymm (marks_sub hX hn hx hy p) (marks_sub hX hn hy hx p.symm)

private theorem label_of_exceptional (hx : Exceptional x) : label x = marks x := by
  classical
  have h : ∃ z ∈ patch x, Exceptional z := ⟨x, Or.inl rfl, hx⟩
  unfold label selectMarks
  rw [dite_eq_left h]
  have h' := h.choose_spec
  rcases h'.1 with e | p
  · rw [e]
  · exact (marks_eq hX hn hx h'.2 p).symm

private theorem label_of_paired (p : Paired x y) (hy : Exceptional y) :
    label x = marks y := by
  classical
  by_cases hx : Exceptional x
  · exact (label_of_exceptional hX hn hx).trans (marks_eq hX hn hx hy p)
  have h : ∃ z ∈ patch x, Exceptional z := ⟨y, Or.inr p, hy⟩
  unfold label selectMarks
  rw [dite_eq_left h]
  have h' := h.choose_spec
  rcases patch_sub p hx h'.1 with e | q
  · rw [e]
  · exact (marks_eq hX hn hy h'.2 q).symm

private theorem label_eq (p : Paired x y) : label x = label y := by
  by_cases hx : Exceptional x
  · rw [label_of_exceptional hX hn hx, label_of_paired hX hn p.symm hx]
  by_cases hy : Exceptional y
  · rw [label_of_exceptional hX hn hy, label_of_paired hX hn p hy]
  exact congrArg selectMarks (Set.Subset.antisymm (patch_sub p hx) (patch_sub p.symm hy))

omit hX hn [FiniteDimensional ℝ X] in
private theorem not_mem_neg_patch (hx : ‖x‖ = 1) : x ∉ patch (-x) := by
  rintro (he | h)
  · have hz : (2 : ℝ) • x = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp he
    have := congrArg norm hz
    norm_num [norm_smul, hx] at this
  · have := h.2.2
    simp at this

omit hX hn [FiniteDimensional ℝ X] in
private theorem marks_ne (hx : ‖x‖ = 1) (he : Exceptional x) : marks x ≠ marks (-x) := by
  intro h
  have e : x ∈ marks x := ⟨Or.inl rfl, he⟩
  rw [h] at e
  exact not_mem_neg_patch hx e.1

private theorem label_ne (hu : ‖x‖ = 1) : label x ≠ label (-x) := by
  classical
  by_cases h : ∃ z ∈ patch x, Exceptional z
  · obtain ⟨z, (e | p), he⟩ := h
    · subst z
      rw [label_of_exceptional hX hn he, label_of_exceptional hX hn he.neg]
      exact marks_ne hu he
    · rw [label_of_paired hX hn p he, label_of_paired hX hn p.neg he.neg]
      exact marks_ne p.2.1 he
  have h' : ¬ ∃ z ∈ patch (-x), Exceptional z := by
    rintro ⟨z, (e | p), he⟩
    · subst z
      exact h ⟨x, Or.inl rfl, by simpa using he.neg⟩
    · exact h ⟨-z, Or.inr (by simpa using p.neg), he.neg⟩
  unfold label selectMarks
  rw [dite_eq_right h, dite_eq_right h']
  intro e
  have hm : x ∈ patch x := Or.inl rfl
  exact not_mem_neg_patch hu (e ▸ hm)

end Brass

open Brass in
/-- Lemma 3.3, the two-colouring with opposite colours at antipodes. -/
theorem circle_colouring (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (hX : Module.finrank ℝ X = 2) (hn : ¬ SquarePlane X) :
    ∃ c : X → ZMod 3, (∀ x, ‖x‖ = 1 → c x ≠ 0 ∧ c (-x) = -c x) ∧
      ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → ‖x-y‖ = 1 → c x = -c y := by
  classical
  let c (x : X) : ZMod 3 := if WellOrderingRel (label x) (label (-x)) then 1 else -1
  have hn' (x : X) (hx : ‖x‖ = 1) : c (-x) = -c x := by
    unfold c
    rw [neg_neg]
    rcases trichotomous_of WellOrderingRel (label x) (label (-x)) with h | h | h
    · rw [ite_eq_left h, ite_eq_right (asymm h)]
    · exact (label_ne hX hn hx h).elim
    · rw [ite_eq_left h, ite_eq_right (asymm h), neg_neg]
  refine ⟨c, fun x hx => ⟨?_, hn' x hx⟩, ?_⟩
  · unfold c
    split <;> decide
  · intro x y hx hy hd
    have p : Paired x (-y) := ⟨hx, by rw [norm_neg, hy], by rw [← sub_eq_add_neg, hd]⟩
    rw [← hn' y hy]
    unfold c
    rw [label_eq hX hn p, label_eq hX hn p.neg]

end GraphPuzzles.VectorFlows
