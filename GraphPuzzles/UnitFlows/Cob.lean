module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Cochains with coefficients modulo five

Use ordered lists for simplices. The recursive coboundary includes the
augmentation at the empty list. Each term deletes one vertex and the
sign changes at each deletion position.
-/

namespace GraphPuzzles.UnitFlows

abbrev K := ZMod 5
abbrev Co (X : Type) := List X → K

def cob {X : Type} (f : Co X) : Co X
  | [] => 0
  | x :: xs => f xs - cob (fun l => f (x :: l)) xs

theorem cob_minus {X : Type} (f g : Co X) (l : List X) :
    cob (fun t => f t - g t) l = cob f l - cob g l := by
  induction l generalizing f g with
  | nil => simp [cob]
  | cons y l ih =>
    simp only [cob, ih]
    rw [sub_sub_sub_comm]

@[simp] theorem cob_cob {X : Type} (f : Co X) (l : List X) : cob (cob f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [cob]
    change cob f l - cob (fun t => f t - cob (fun q => f (x :: q)) t) l = 0
    rw [cob_minus, ih, sub_zero, sub_self]

theorem cob_add {X : Type} (f g : Co X) (l : List X) :
    cob (fun t => f t + g t) l = cob f l + cob g l := by
  induction l generalizing f g with
  | nil => simp [cob]
  | cons x l ih => simp only [cob, ih, add_sub_add_comm]

theorem cob_congr_faces {A : Type} {f g : Co A} (l : List A)
    (h : ∀ t : List A, t.length + 1 = l.length → t ⊆ l → f t = g t) : cob f l = cob g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    rw [cob, cob, h l rfl (List.subset_cons_of_subset _ (List.Subset.refl l))]
    congr 1
    exact ih fun t ht hs => h (x :: t) (by simpa using ht) (List.cons_subset_cons x hs)

theorem cob_map {A B : Type} (T : A → B) (f : Co B) (l : List A) :
    cob f (l.map T) = cob (fun t => f (t.map T)) l := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, cob]
    exact congrArg (f (l.map T) - ·) (ih _)

/-- The local constraints on a labelling. Every admissible set with three
or more labels has a phase that advances by one under cyclic permutation. -/
structure CochainData (X : Type) [DecidableEq X] where
  rot : X → X
  rot5 : ∀ x, rot (rot (rot (rot (rot x)))) = x
  good : Finset X → Prop
  sub : ∀ {s t}, s ⊆ t → good t → good s
  stable : ∀ {s}, good s → good (s.image rot)
  card : ∀ {s}, good s → s.card ≤ 12
  phase : Finset X → K
  phase_rot : ∀ {s}, good s → 3 ≤ s.card → phase (s.image rot) = phase s + 1

end GraphPuzzles.UnitFlows
