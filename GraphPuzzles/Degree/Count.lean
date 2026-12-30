module

public import GraphPuzzles.Degree.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.DiscreteSubset
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Signed counts of regular zeros

The inverse function theorem isolates each regular zero. Admissibility
keeps the zeros in a compact subset of the domain, so their number is
finite. Splitting the sum of the signs gives additivity and excision.
-/

namespace BrouwerDegree

open scoped Classical

variable {n : ℕ} {U V W : Set (Space n)} {f : Space n → Space n}

theorem Admissible.zero_of_closure (h : Admissible U f) {x : Space n}
    (hx : x ∈ closure U) (hz : f x = 0) : x ∈ zeros U f := by
  refine ⟨?_, hz⟩
  by_contra hn
  exact h.free x (by rw [h.isOpen.frontier_eq]; exact ⟨hx, hn⟩) hz

theorem Admissible.compact_zeros (h : Admissible U f) : IsCompact (zeros U f) := by
  have he : zeros U f = closure U ∩ f ⁻¹' {0} := by
    exact Set.Subset.antisymm (fun _ hx => ⟨subset_closure hx.1, hx.2⟩)
      (fun _ hx => h.zero_of_closure hx.1 hx.2)
  rw [he]
  exact h.compact.of_isClosed_subset
    (h.cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton)
    Set.inter_subset_left

/-- Each regular zero has an open neighbourhood containing no other zero. -/
theorem Regular.discrete (h : Regular U f) : IsDiscrete (zeros U f) := by
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_
  intro x hx
  let L := (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero (h.nonsing x hx)
  have hd : HasStrictFDerivAt f (L : Space n →L[ℝ] Space n) x := by
    rw [show (L : Space n →L[ℝ] Space n) = fderiv ℝ f x from
      (fderiv ℝ f x).coe_toContinuousLinearEquivOfDetNeZero (h.nonsing x hx)]
    exact h.smooth.hasStrictFDerivAt (by norm_num)
  let e := hd.toOpenPartialHomeomorph f
  have he : x ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  refine ⟨e.source, e.open_source, Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    exact Set.mem_singleton_iff.mpr (e.injOn hy.1 he (hy.2.2.trans hx.2.symm))
  · exact Set.singleton_subset_iff.mpr ⟨he, hx⟩

theorem Regular.finite (h : Regular U f) : (zeros U f).Finite :=
  h.compact_zeros.finite h.discrete

theorem Regular.mem_zeroSet (h : Regular U f) {x : Space n} :
    x ∈ zeroSet U f ↔ x ∈ zeros U f := by
  simp [zeroSet, h.finite]

/-- Every zero on the closure of the smaller open set lies inside it. -/
theorem Admissible.restrict_of_closure (h : Admissible U f) (hV : IsOpen V) (hv : V ⊆ U)
    (hz : closure V ∩ zeros U f ⊆ V) : Admissible V f := by
  refine ⟨hV, h.compact.of_isClosed_subset isClosed_closure (closure_mono hv),
    h.cont.mono (closure_mono hv), ?_⟩
  intro x hx hx0
  rw [hV.frontier_eq] at hx
  exact hx.2 (hz ⟨hx.1, h.zero_of_closure (closure_mono hv hx.1) hx0⟩)

theorem Admissible.restrict_pair (h : Admissible U f) (hV : IsOpen V) (hW : IsOpen W)
    (hv : V ⊆ U) (hw : W ⊆ U) (hd : Disjoint V W) (hz : zeros U f ⊆ V ∪ W) :
    Admissible V f ∧ Admissible W f := by
  constructor
  · refine h.restrict_of_closure hV hv (fun x hx => ?_)
    exact (hz hx.2).resolve_right (Set.disjoint_left.mp (hd.closure_left hW) hx.1)
  · refine h.restrict_of_closure hW hw (fun x hx => ?_)
    exact (hz hx.2).resolve_left (Set.disjoint_left.mp (hd.symm.closure_left hV) hx.1)

theorem Admissible.restrict (h : Admissible U f) (hV : IsOpen V)
    (hv : V ⊆ U) (hz : zeros U f ⊆ V) : Admissible V f :=
  h.restrict_of_closure hV hv (fun _ hx => hz hx.2)

theorem Regular.of_subset (h : Regular U f) (hv : V ⊆ U) (hV : Admissible V f) : Regular V f :=
  ⟨hV, h.smooth, fun x hx => h.nonsing x ⟨hv hx.1, hx.2⟩⟩

theorem Regular.restrict_pair (h : Regular U f) (hV : IsOpen V) (hW : IsOpen W)
    (hv : V ⊆ U) (hw : W ⊆ U) (hd : Disjoint V W) (hz : zeros U f ⊆ V ∪ W) :
    Regular V f ∧ Regular W f := by
  obtain ⟨h₁, h₂⟩ := h.toAdmissible.restrict_pair hV hW hv hw hd hz
  exact ⟨h.of_subset hv h₁, h.of_subset hw h₂⟩

theorem Regular.restrict (h : Regular U f) (hV : IsOpen V)
    (hv : V ⊆ U) (hz : zeros U f ⊆ V) : Regular V f :=
  h.of_subset hv (h.toAdmissible.restrict hV hv hz)

/-- Additivity for two disjoint open sets covering the zeros. -/
theorem Regular.count_add (h : Regular U f) (hV : IsOpen V) (hW : IsOpen W)
    (hv : V ⊆ U) (hw : W ⊆ U) (hd : Disjoint V W) (hz : zeros U f ⊆ V ∪ W) :
    count U f = count V f + count W f := by
  obtain ⟨rV, rW⟩ := h.restrict_pair hV hW hv hw hd hz
  have hu : zeroSet U f = zeroSet V f ∪ zeroSet W f := by
    ext x
    rw [h.mem_zeroSet, Finset.mem_union, rV.mem_zeroSet, rW.mem_zeroSet]
    constructor
    · intro hx
      exact (hz hx).imp (fun hxv => ⟨hxv, hx.2⟩) (fun hxw => ⟨hxw, hx.2⟩)
    · rintro (hx | hx)
      · exact ⟨hv hx.1, hx.2⟩
      · exact ⟨hw hx.1, hx.2⟩
  have hdis : Disjoint (zeroSet V f) (zeroSet W f) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact Set.disjoint_left.mp hd (rV.mem_zeroSet.mp hx).1 (rW.mem_zeroSet.mp hy).1
  unfold count
  rw [hu, Finset.sum_union hdis]

/-- Removing a region free of zeros leaves the signed count unchanged. -/
theorem Regular.count_excision (h : Regular U f) (hV : IsOpen V)
    (hv : V ⊆ U) (hz : zeros U f ⊆ V) : count U f = count V f := by
  have rV := h.restrict hV hv hz
  have he : zeroSet U f = zeroSet V f := by
    ext x
    rw [h.mem_zeroSet, rV.mem_zeroSet]
    exact ⟨fun hx => ⟨hz hx, hx.2⟩, fun hx => ⟨hv hx.1, hx.2⟩⟩
  unfold count
  rw [he]

theorem count_eq_zero (hz : ∀ x ∈ U, f x ≠ 0) : count U f = 0 := by
  have he : zeros U f = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => hz x hx.1 hx.2
  simp [count, zeroSet, he]

theorem count_id (h0 : (0 : Space n) ∈ U) : count U id = 1 := by
  have he : zeros U id = {0} := by
    exact Set.Subset.antisymm (fun _ hx => hx.2) (Set.singleton_subset_iff.mpr ⟨h0, rfl⟩)
  have hj : jac id (0 : Space n) = 1 := by
    rw [jac, fderiv_id]
    exact LinearMap.det_id
  have hz : zeroSet U id = {0} := by
    have hf : (zeros U id).Finite := he.symm ▸ Set.finite_singleton _
    ext x
    rw [zeroSet, dite_eq_left hf, Set.Finite.mem_toFinset, he, Set.mem_singleton_iff,
      Finset.mem_singleton]
  rw [count, hz, Finset.sum_singleton, hj]
  norm_num [sgn]

end BrouwerDegree
