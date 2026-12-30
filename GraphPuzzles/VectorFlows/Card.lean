module

public import GraphPuzzles.VectorFlows.CardGrid
public import GraphPuzzles.VectorFlows.FourCover
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Push
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The minimum cardinality in Theorem 4.3

Two equal differences from distinct ordered pairs force an equilateral
parallelogram. Its plane is isometric to the maximum-norm plane.
The resulting eight or twelve differences give a smallest universal set.
-/

namespace GraphPuzzles.VectorFlows

open scoped ENat Classical

variable {X : Type*} [NormedAddCommGroup X] {p : Fin 4 → X}

theorem Equilateral.inj (hp : Equilateral p) : Function.Injective p := by
  intro i j he
  by_contra hij
  simpa [he] using hp i j hij

theorem Equilateral.unitSet (hp : Equilateral p) : UnitSet (Differences p) := by
  rintro _ ⟨i, j, hij, rfl⟩
  exact ⟨hp i j hij, j, i, hij.symm, (neg_sub _ _).symm⟩

private theorem differences_eq_of_reindex {q : Fin 4 → X} (hq : Equilateral q)
    (r : Fin 4 → Fin 4) (x : X) (hr : ∀ i, p (r i) - x = q i) :
    Differences p = Differences q := by
  have hi : Function.Injective r := fun i j he =>
    hq.inj (by rw [← hr, ← hr, he])
  have hs := Finite.surjective_of_injective hi
  have he (i j) : p (r i) - p (r j) = q i - q j := by rw [← hr, ← hr]; abel
  ext z
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    obtain ⟨a, rfl⟩ := hs i
    obtain ⟨b, rfl⟩ := hs j
    exact ⟨a, b, fun h => hij (congrArg r h), (he a b).symm⟩
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨r a, r b, hi.ne hab, he a b⟩

variable [NormedSpace ℝ X]

private theorem no_double (hp : Equilateral p) {i j k l : Fin 4} (hij : i ≠ j)
    (he : p k - p l = (2 : ℝ) • (p i - p j)) : False := by
  have h : ‖p k - p l‖ ≤ 1 := by
    by_cases hkl : k = l
    · simp [hkl]
    exact (hp k l hkl).le
  rw [he, norm_smul, hp i j hij, Real.norm_eq_abs] at h
  norm_num at h

/-- Two distinct ordered pairs giving the same difference form opposite sides. -/
theorem square_of_collision (hp : Equilateral p) {i j k l : Fin 4}
    (hij : i ≠ j) (hne : (i,j) ≠ (k,l)) (he : p i - p j = p k - p l) :
    SquarePlane X ∧ (Differences p).encard = 8 := by
  have hlj : l ≠ j := by
    intro h
    subst l
    exact hne (Prod.ext (hp.inj (sub_left_inj.mp he)) rfl)
  have hkj : k ≠ j := by
    intro h
    subst j
    apply no_double hp hij (k := i) (l := l)
    rw [two_smul, ← sub_add_sub_cancel (p i) (p k) (p l), he]
  have hil : i ≠ l := by
    intro h
    subst l
    apply no_double hp hij (k := k) (l := j)
    rw [two_smul, ← sub_add_sub_cancel (p k) (p i) (p j), he]
  let u := p i - p j
  let v := p l - p j
  have hu : ‖u‖ = 1 := hp i j hij
  have hv : ‖v‖ = 1 := hp l j hlj
  have hd : u + v = p k - p j := by unfold u v; rw [he, sub_add_sub_cancel]
  have hplus : ‖u + v‖ = 1 := by rw [hd]; exact hp k j hkj
  have hminus : ‖u - v‖ = 1 := by
    rw [show u - v = p i - p l by unfold u v; abel]
    exact hp i l hil
  refine ⟨⟨u, v, norm_square_plane hu hv hplus hminus⟩, ?_⟩
  let T := squareEmbedding hu hv hplus hminus
  have hr (a : Fin 4) : p (![j,i,l,k] a) - p j = squarePoints T a := by
    rw [show squarePoints T = ![0,u,v,u+v] from squarePoints_eq hu hv hplus hminus]
    fin_cases a
    · exact sub_self _
    · rfl
    · rfl
    · exact hd.symm
  rw [differences_eq_of_reindex (square_equilateral T) _ _ hr, square_differences]

/-- Every four-point unit equilateral set gives twelve or eight differences.
In the latter case the space contains a parallelogram unit ball in a plane. -/
theorem differences_dichotomy (hp : Equilateral p) :
    (Differences p).encard = 12 ∨ (SquarePlane X ∧ (Differences p).encard = 8) := by
  let s := (Finset.univ : Finset (Fin 4)).offDiag
  let f (z : Fin 4 × Fin 4) := p z.1 - p z.2
  by_cases h : Set.InjOn f (s : Set (Fin 4 × Fin 4))
  · left
    have him : Differences p = f '' (s : Set (Fin 4 × Fin 4)) := by
      ext z
      simp [Differences, s, f, Set.mem_image, Prod.exists]
    rw [him, h.encard_image, Set.encard_coe_eq_coe_finsetCard, show s.card = 12 by simp [s, Finset.offDiag_card]]
    norm_num
  · right
    unfold Set.InjOn at h
    push Not at h
    obtain ⟨⟨i,j⟩, hij, ⟨k,l⟩, _, he, hne⟩ := h
    exact square_of_collision hp (Finset.mem_offDiag.mp hij).2.2 hne he

/-- A translated unit equilateral parallelogram is precisely the configuration
that characterises a maximum-norm plane in the space. -/
theorem squarePlane_iff_parallelogram :
    SquarePlane X ↔ ∃ u v : X, Equilateral ![0, u, v, u + v] := by
  constructor
  · rintro ⟨u, v, h⟩
    have hu : ‖u‖ = 1 := by simpa using h 1 0
    have hv : ‖v‖ = 1 := by simpa using h 0 1
    have hp : ‖u + v‖ = 1 := by simpa using h 1 1
    have hm : ‖u - v‖ = 1 := by simpa [sub_eq_add_neg] using h 1 (-1)
    refine ⟨u, v, ?_⟩
    rw [← squarePoints_eq hu hv hp hm]
    exact square_equilateral _
  · rintro ⟨u, v, h⟩
    have hu : ‖u - 0‖ = 1 := h 1 0 (by decide)
    have hv : ‖v - 0‖ = 1 := h 2 0 (by decide)
    have hp : ‖u + v - 0‖ = 1 := h 3 0 (by decide)
    have hm : ‖u - v‖ = 1 := h 1 2 (by decide)
    rw [sub_zero] at hu hv hp
    exact ⟨u, v, norm_square_plane hu hv hp hm⟩

theorem squarePlane_iff_eight :
    SquarePlane X ↔ ∃ p : Fin 4 → X, Equilateral p ∧ (Differences p).encard = 8 := by
  constructor
  · intro hs
    obtain ⟨T⟩ := square_embedding_of_plane hs
    exact ⟨_, square_equilateral T, square_differences T⟩
  · rintro ⟨p, hp, hn⟩
    rcases differences_dichotomy hp with h | h
    · rw [hn] at h
      norm_num at h
    · exact h.1

/-- The cardinality comparison also covers infinite sets, of extended size infinity. -/
theorem minimum_palette (hex : ∃ p : Fin 4 → X, Equilateral p) :
    IsLeast {n : ℕ∞ | ∃ S : Set X, UnitSet S ∧ Universal S ∧ S.encard = n}
      (if SquarePlane X then 8 else 12) := by
  have hu {p : Fin 4 → X} (hp : Equilateral p) : Universal (Differences p) :=
    (four_equivalence hp.unitSet).1.mpr
      ((four_equivalence hp.unitSet).2.mpr ⟨_, hp, Set.Subset.refl _⟩)
  constructor
  · split
    · rename_i h
      obtain ⟨p, hp, hn⟩ := squarePlane_iff_eight.mp h
      exact ⟨_, hp.unitSet, hu hp, hn⟩
    · rename_i h
      obtain ⟨p, hp⟩ := hex
      exact ⟨_, hp.unitSet, hu hp, (differences_dichotomy hp).resolve_right (fun hs => h hs.1)⟩
  · rintro _ ⟨S, hS, hU, rfl⟩
    obtain ⟨p, hp, hs⟩ := points_of_k4 hS ((four_equivalence hS).1.mp hU)
    refine le_trans ?_ (Set.encard_le_encard hs)
    rcases differences_dichotomy hp with h | ⟨h, hn⟩
    · rw [h]
      split <;> norm_num
    · simp [h, hn]

end GraphPuzzles.VectorFlows
