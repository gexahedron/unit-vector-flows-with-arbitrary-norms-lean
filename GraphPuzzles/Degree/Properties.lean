module

public import GraphPuzzles.Degree.Construction
public import GraphPuzzles.Degree.Change
public import GraphPuzzles.Degree.Finite
public import GraphPuzzles.Degree.RegularZeros

@[expose] public section

/-!
# Properties of the Brouwer degree at zero

Finite additivity and the formula for linear changes of variables follow
by simultaneous approximation. Homotopy invariance then reduces each
isolated nonsingular zero to its linear part.
-/

namespace BrouwerDegree

variable {n : ℕ} {U V W : Set (Space n)} {f g : Space n → Space n}

/-- Near approximations have no zeros outside an open set containing all
the original zeros. -/
theorem Admissible.zeros_stable (h : Admissible U f) (ho : IsOpen V) (hz : zeros U f ⊆ V) :
    ∃ r : ℝ, 0 < r ∧ ∀ g, Near U f g r → zeros U g ⊆ V := by
  obtain ⟨r, hr, hgap⟩ := h.gap_off ho hz
  refine ⟨r, hr, fun g hnear x hx => ?_⟩
  by_contra hn
  have hc := subset_closure hx.1
  have hlt := hnear x hc
  rw [hx.2, dist_zero_right] at hlt
  exact (hgap x ⟨hc, hn⟩).not_gt hlt

theorem Admissible.degree_eq_zero (h : Admissible U f) (hz : ∀ x ∈ U, f x ≠ 0) :
    degree U f = 0 := by
  obtain ⟨r, hr, hb⟩ := h.radius
  obtain ⟨s, hs, hc⟩ := h.zeros_stable isOpen_empty (fun x hx => (hz x hx.1 hx.2).elim)
  obtain ⟨g, hg, hne⟩ := h.approx (lt_min hr hs)
  rw [h.degree_eq_count_of_near hg hr hb (hne.mono Set.Subset.rfl (min_le_left _ _))]
  have hgz := hc g (hne.mono Set.Subset.rfl (min_le_right _ _))
  exact count_eq_zero (fun x hx he => hgz (show x ∈ zeros U g from ⟨hx, he⟩))

theorem Admissible.exists_zero (h : Admissible U f) (hd : degree U f ≠ 0) :
    ∃ x ∈ U, f x = 0 := by
  by_contra! hz
  exact hd (h.degree_eq_zero hz)

theorem Admissible.degree_add (h : Admissible U f) (hV : IsOpen V) (hW : IsOpen W)
    (hv : V ⊆ U) (hw : W ⊆ U) (hd : Disjoint V W) (hz : zeros U f ⊆ V ∪ W) :
    Admissible V f ∧ Admissible W f ∧ degree U f = degree V f + degree W f := by
  obtain ⟨av, aw⟩ := h.restrict_pair hV hW hv hw hd hz
  refine ⟨av, aw, ?_⟩
  obtain ⟨r, hr, hb⟩ := h.radius
  obtain ⟨s, hs, hc⟩ := av.radius
  obtain ⟨t, ht, he⟩ := aw.radius
  obtain ⟨u, hu, hf⟩ := h.zeros_stable (hV.union hW) hz
  obtain ⟨g, hg, hne⟩ := h.approx (lt_min (lt_min hr hs) (lt_min ht hu))
  have hz' := hf g (hne.mono Set.Subset.rfl ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨rv, rw'⟩ := hg.restrict_pair hV hW hv hw hd hz'
  rw [h.degree_eq_count_of_near hg hr hb
        (hne.mono Set.Subset.rfl ((min_le_left _ _).trans (min_le_left _ _))),
      av.degree_eq_count_of_near rv hs hc (hne.mono hv ((min_le_left _ _).trans (min_le_right _ _))),
      aw.degree_eq_count_of_near rw' ht he (hne.mono hw ((min_le_right _ _).trans (min_le_left _ _)))]
  exact hg.count_add hV hW hv hw hd hz'

/-- (D1) A finite disjoint open cover of the zeros computes the degree by summation. -/
theorem Admissible.degree_sum (h : Admissible U f) {ι : Type} [Fintype ι]
    (V : ι → Set (Space n)) (ho : ∀ i, IsOpen (V i)) (hv : ∀ i, V i ⊆ U)
    (hd : Pairwise (Function.onFun Disjoint V)) (hz : zeros U f ⊆ ⋃ i, V i) :
    (∀ i, Admissible (V i) f) ∧ degree U f = ∑ i, degree (V i) f :=
  finite_additivity degree Admissible.degree_add Admissible.degree_eq_zero h V ho hv hd hz

theorem Admissible.excision (h : Admissible U f) (hV : IsOpen V)
    (hv : V ⊆ U) (hz : zeros U f ⊆ V) : degree U f = degree V f := by
  obtain ⟨_, he, hadd⟩ := h.degree_add hV isOpen_empty hv (Set.empty_subset U)
    (by simp) (by simpa using hz)
  rw [hadd, he.degree_eq_zero (by simp), add_zero]

/-- (D3) The derivative needs to be invertible only at the zeros.
Lean's total derivative is zero at points of non-differentiability. -/
theorem Admissible.degree_regular (h : Admissible U f) (hn : ∀ x ∈ zeros U f, jac f x ≠ 0) :
    (zeros U f).Finite ∧ degree U f = count U f :=
  regular_zeros degree Regular.degree_eq_count Admissible.degree_sum degree_homotopy h hn

/-- (D4) Source and target changes contribute their two orientation signs. -/
theorem Admissible.degree_change (h : Admissible U f) (A B : Space n ≃L[ℝ] Space n) :
    degree (A '' U) (fun x => B (f (A.symm x))) =
      sgn A.toContinuousLinearMap.det * sgn B.toContinuousLinearMap.det * degree U f := by
  obtain ⟨r, hr, hb⟩ := h.radius
  obtain ⟨s, hs, hc⟩ := (h.change A B).radius
  obtain ⟨δ, hd, hδ⟩ := near_change U f A B hs
  obtain ⟨g, hg, hne⟩ := h.approx (lt_min hr hd)
  rw [h.degree_eq_count_of_near hg hr hb (hne.mono Set.Subset.rfl (min_le_left _ _)),
    (h.change A B).degree_eq_count_of_near (hg.change A B) hs hc
      (hδ g (hne.mono Set.Subset.rfl (min_le_right _ _)))]
  exact hg.count_change A B

/-- Normalisation on every bounded open neighbourhood of the origin. -/
theorem degree_id (ho : IsOpen U) (hc : IsCompact (closure U)) (h0 : (0 : Space n) ∈ U) :
    degree U id = 1 := by
  have ha : Admissible U id := by
    refine ⟨ho, hc, continuous_id.continuousOn, ?_⟩
    intro x hx he
    rw [ho.frontier_eq] at hx
    exact hx.2 (by rwa [show x = 0 from he])
  have hj (x : Space n) : jac id x = 1 := by
    rw [jac, fderiv_id]
    exact LinearMap.det_id
  rw [(ha.degree_regular (by intro x _; rw [hj]; exact one_ne_zero)).2, count_id h0]

end BrouwerDegree
