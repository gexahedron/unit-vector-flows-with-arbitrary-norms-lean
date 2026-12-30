module

public import GraphPuzzles.Degree.Properties
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Boundary values, reflection and a single regular zero

These consequences let the two local computations in the degree argument
of Section 5 be used independently of a choice of coordinates.
-/

namespace BrouwerDegree

variable {n : ℕ} {U : Set (Space n)} {f g : Space n → Space n}

/-- Two continuous maps agreeing on the boundary have the same degree. -/
theorem Admissible.degree_eq_on_frontier (h : Admissible U f) (hg : ContinuousOn g (closure U))
    (he : Set.EqOn f g (frontier U)) : degree U f = degree U g := by
  let H := fun (t : ℝ) (x : Space n) => f x + t • (g x - f x)
  have hc : ContinuousOn (Function.uncurry H) (Set.Icc (0 : ℝ) 1 ×ˢ closure U) := by
    have hs : Set.MapsTo Prod.snd (Set.Icc (0 : ℝ) 1 ×ˢ closure U) (closure U) := fun _ hx => hx.2
    have hf' := h.cont.comp continuous_snd.continuousOn hs
    have hg' := hg.comp continuous_snd.continuousOn hs
    exact hf'.add (continuous_fst.continuousOn.smul (hg'.sub hf'))
  have ha (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) : Admissible U (H t) := by
    refine ⟨h.isOpen, h.compact, h.cont.add ((show ContinuousOn (fun _ : Space n => t) (closure U) from continuousOn_const).smul (hg.sub h.cont)), ?_⟩
    intro x hx
    simpa [H, ← he hx] using h.free x hx
  have h0 : H 0 = f := by funext x; simp [H]
  have h1 : H 1 = g := by funext x; simp [H]
  rw [← h0, ← h1]
  exact degree_homotopy H hc ha

/-- Reflection symmetry of the boundary data forces vanishing degree. -/
theorem Admissible.degree_reflection (h : Admissible U f) (A : Space n ≃L[ℝ] Space n)
    (hu : A '' U = U) (hd : A.toContinuousLinearMap.det < 0)
    (hs : ∀ x ∈ frontier U, f (A x) = f x) : degree U f = 0 := by
  let I := ContinuousLinearEquiv.refl ℝ (Space n)
  have he := h.degree_change A I
  have ha := h.change A I
  rw [hu] at he ha
  have heq : Set.EqOn f (fun x => I (f (A.symm x))) (frontier U) := by
    intro x hx
    have him : A '' frontier U = frontier U :=
      (A.toHomeomorph.image_frontier U).trans (congrArg frontier hu)
    have hx' : x ∈ A '' frontier U := by rwa [him]
    obtain ⟨y, hy, rfl⟩ := hx'
    change f (A y) = f (A.symm (A y))
    rw [A.symm_apply_apply]
    exact hs y hy
  have hI : I.toContinuousLinearMap.det = 1 := LinearMap.det_id
  rw [← h.degree_eq_on_frontier ha.cont heq, hI, show sgn 1 = 1 by norm_num [sgn],
    show sgn A.toContinuousLinearMap.det = -1 by simp [sgn, hd, hd.not_gt]] at he
  omega

/-- A single nonsingular zero contributes its orientation sign. -/
theorem Admissible.degree_singleton (h : Admissible U f) {x : Space n}
    (hz : zeros U f = {x}) (hn : jac f x ≠ 0) : degree U f = sgn (jac f x) := by
  classical
  obtain ⟨hf, he⟩ := h.degree_regular (by simpa [hz] using hn)
  have hs : zeroSet U f = {x} := by
    ext y
    rw [zeroSet, dite_eq_left hf, Set.Finite.mem_toFinset, hz, Set.mem_singleton_iff,
      Finset.mem_singleton]
  rw [he, count, hs, Finset.sum_singleton]

end BrouwerDegree
