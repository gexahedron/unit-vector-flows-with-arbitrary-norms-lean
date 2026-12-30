module

public import GraphPuzzles.Degree.Linearization
import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Degree at maps with invertible derivatives at the zeros

Each zero can be enclosed in a ball small enough for linearisation. We
choose disjoint balls, apply finite additivity and compute the contribution
on each ball by homotopy invariance. Smoothness is needed only for the
affine maps obtained by linearisation.
-/

namespace BrouwerDegree

open Metric Filter

variable {n : ℕ}

/-- The regular zero formula (D3). Differentiability with invertible
derivative is required only at points of the zero set. -/
theorem regular_zeros (D : Set (Space n) → (Space n → Space n) → ℤ)
    (hreg : ∀ {U : Set (Space n)} {f : Space n → Space n}, Regular U f → D U f = count U f)
    (hadd : ∀ {U : Set (Space n)} {f : Space n → Space n}, Admissible U f →
      ∀ {ι : Type} [Fintype ι] (V : ι → Set (Space n)), (∀ i, IsOpen (V i)) →
        (∀ i, V i ⊆ U) → Pairwise (Function.onFun Disjoint V) →
        zeros U f ⊆ ⋃ i, V i → (∀ i, Admissible (V i) f) ∧ D U f = ∑ i, D (V i) f)
    (hhom : ∀ {U : Set (Space n)} (H : ℝ → Space n → Space n),
      ContinuousOn (Function.uncurry H) (Set.Icc (0 : ℝ) 1 ×ˢ closure U) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Admissible U (H t)) → D U (H 0) = D U (H 1))
    {U : Set (Space n)} {f : Space n → Space n}
    (h : Admissible U f) (hn : ∀ x ∈ zeros U f, jac f x ≠ 0) :
    (zeros U f).Finite ∧ D U f = count U f := by
  classical
  have hfinite := h.finite_of_nonsing hn
  refine ⟨hfinite, ?_⟩
  let t := zeroSet U f
  have ht (x : Space n) : x ∈ t ↔ x ∈ zeros U f := by
    simp [t, zeroSet, hfinite]
  obtain ⟨V, hV, hd⟩ := t.finite_toSet.t2_separation
  have patch (x : t) : ∃ W : Set (Space n), IsOpen W ∧ x.val ∈ W ∧
      W ⊆ V x ∩ U ∧ D W f = sgn (jac f x) := by
    have hx := (ht x).mp x.property
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (inter_mem ((hV x).2.mem_nhds (hV x).1) (h.isOpen.mem_nhds hx.1))
    obtain ⟨ε, hε, hsmall⟩ := h.linearization hx (hn _ hx)
    obtain ⟨r, hr, hlt⟩ := exists_between (lt_min hδ hε)
    obtain ⟨hrδ, hrε⟩ := lt_min_iff.mp hlt
    obtain ⟨H, h0, hc, ha, h1, hcount⟩ := hsmall r hr hrε
    refine ⟨ball x.val r, isOpen_ball, mem_ball_self hr,
      (ball_subset_ball hrδ.le).trans hball, ?_⟩
    exact (congrArg (D (ball x.val r)) h0.symm).trans
      ((hhom H hc ha).trans ((hreg h1).trans hcount))
  choose W ho hw hs he using patch
  have hsub (x : t) : W x ⊆ U := (hs x).trans Set.inter_subset_right
  have hdis : Pairwise (Function.onFun Disjoint W) := by
    intro x y hxy
    exact (hd x.property y.property (fun e => hxy (Subtype.ext e))).mono
      ((hs x).trans Set.inter_subset_left) ((hs y).trans Set.inter_subset_left)
  have hcover : zeros U f ⊆ ⋃ x, W x := by
    intro x hx
    let i : t := ⟨x, (ht x).mpr hx⟩
    exact Set.mem_iUnion.mpr ⟨i, hw i⟩
  rw [(hadd h W ho hsub hdis hcover).2, count]
  conv_rhs => rw [← Finset.sum_attach, Finset.attach_eq_univ]
  exact Finset.sum_congr rfl fun x _ => he x

end BrouwerDegree
