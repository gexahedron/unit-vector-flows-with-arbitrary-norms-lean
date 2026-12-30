module

public import GraphPuzzles.Degree.Count
public import GraphPuzzles.Degree.Local
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Integrating near regular zeros

The inverse function theorem gives a local formula around each zero. The
complement of their disjoint neighbourhoods in the closed domain is compact
and contains no zeros. This permits a single support radius for every test
function, including when there are no zeros.
-/

namespace BrouwerDegree

open MeasureTheory Filter
open scoped Topology

variable {n : ℕ} {U : Set (Space n)} {f : Space n → Space n}

/-- A uniform positive lower bound away from an open set containing all zeros. -/
theorem Admissible.gap_off (h : Admissible U f) {W : Set (Space n)}
    (hW : IsOpen W) (hz : zeros U f ⊆ W) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ closure U \ W, ε ≤ ‖f x‖ := by
  refine (h.compact.diff hW).exists_forall_le' (h.cont.norm.mono Set.sdiff_subset) ?_
  intro x hx
  exact norm_pos_iff.mpr fun he => hx.2 (hz (h.zero_of_closure hx.1 he))

/-- For sufficiently small support, the integral of the pullback of a
test density is the signed count multiplied by its total mass. -/
theorem Regular.integral_count (h : Regular U f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b : Space n → ℝ, Continuous b →
      (∀ y, ε ≤ ‖y‖ → b y = 0) →
      (∫ x in U, jac f x * b (f x)) = (count U f : ℝ) * ∫ y, b y := by
  classical
  let t := zeroSet U f
  obtain ⟨V, hV, hd⟩ := t.finite_toSet.t2_separation
  have patches (x : Space n) (hx : x ∈ t) :
      ∃ (W : Set (Space n)) (δ : ℝ), IsOpen W ∧ x ∈ W ∧ W ⊆ V x ∩ U ∧ 0 < δ ∧
        ∀ b : Space n → ℝ, Continuous b → (∀ y, δ ≤ ‖y‖ → b y = 0) →
          (∫ z in W, jac f z * b (f z)) = (sgn (jac f x) : ℝ) * ∫ y, b y := by
    have hz := h.mem_zeroSet.mp hx
    obtain ⟨W, ho, hw, hs, δ, hδ, he⟩ :=
      h.integral_local hz (inter_mem ((hV x).2.mem_nhds (hV x).1) (h.isOpen.mem_nhds hz.1))
    exact ⟨W, δ, ho, hw, hs, hδ, he⟩
  choose! W δ ho hw hs hδ he using patches
  let D := ⋃ x ∈ t, W x
  have hdU : D ⊆ U :=
    Set.iUnion_subset fun x => Set.iUnion_subset fun hx => (hs x hx).trans Set.inter_subset_right
  have hD : IsOpen D := isOpen_iUnion fun x => isOpen_iUnion (ho x)
  have hz : zeros U f ⊆ D := by
    intro x hx
    have hxt := h.mem_zeroSet.mpr hx
    exact Set.mem_iUnion₂.mpr ⟨x, hxt, hw x hxt⟩
  obtain ⟨r, hr, hgap⟩ := h.toAdmissible.gap_off hD hz
  obtain ⟨s, hs0, hsδ⟩ := (t.finite_toSet.image δ).isCompact.exists_forall_le'
    continuousOn_id (a := 0) (by rintro _ ⟨x, hx, rfl⟩; exact hδ x hx)
  refine ⟨min r s, lt_min hr hs0, ?_⟩
  intro b hb hvan
  let F (x : Space n) := jac f x * b (f x)
  have hj : Continuous (jac f) :=
    ContinuousLinearMap.continuous_det.comp (h.smooth.continuous_fderiv (by norm_num))
  have hi : IntegrableOn F (closure U) :=
    (hj.mul (hb.comp h.smooth.continuous)).continuousOn.integrableOn_compact h.compact
  have hdW : (↑t : Set (Space n)).PairwiseDisjoint W := by
    intro x hx y hy hxy
    exact (hd hx hy hxy).mono ((hs x hx).trans Set.inter_subset_left)
      ((hs y hy).trans Set.inter_subset_left)
  calc
    (∫ x in U, F x) = ∫ x in D, F x := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero h.isOpen.measurableSet hdU
      intro x hx
      exact mul_eq_zero_of_right _ (hvan _ ((min_le_left r s).trans
        (hgap x ⟨subset_closure hx.1, hx.2⟩)))
    _ = ∑ x ∈ t, ∫ z in W x, F z :=
      integral_biUnion_finset t (fun x hx => (ho x hx).measurableSet) hdW
        (fun x hx => hi.mono_set (((hs x hx).trans Set.inter_subset_right).trans subset_closure))
    _ = ∑ x ∈ t, (sgn (jac f x) : ℝ) * ∫ y, b y := by
      refine Finset.sum_congr rfl fun x hx => he x hx b hb ?_
      intro y hy
      exact hvan _ ((min_le_right r s).trans ((hsδ _ (Set.mem_image_of_mem δ hx)).trans hy))
    _ = (count U f : ℝ) * ∫ y, b y := by rw [← Finset.sum_mul, count, Int.cast_sum]

end BrouwerDegree
