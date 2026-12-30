module

public import GraphPuzzles.Degree.Pullback
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Conservation of flux on the cylinder over a bounded open set

A field whose divergence vanishes on the cylinder, and which vanishes
near its lateral boundary, has the same flux through its two bases.
Extending by zero in the spatial coordinates permits the use of the
divergence theorem on a box, even for an irregular boundary.
-/

noncomputable section

namespace BrouwerDegree

open Set Filter MeasureTheory
open scoped Topology

variable {n : ℕ} {U : Set (Space n)}

/-- Flux conservation for a divergence-free field supported away from
the lateral boundary of the cylinder. The first coordinate is time. -/
theorem flux_eq (ho : IsOpen U) (hc : IsCompact (closure U))
    (H : Fin (n+1) → Space (n+1) → ℝ)
    (hd : ∀ i, Differentiable ℝ (H i))
    (hdiv : ∀ y, ∑ i, fderiv ℝ (H i) y (Pi.single i 1) = 0)
    (hz : ∀ y : Space (n+1), y 0 ∈ Icc (0 : ℝ) 1 → Fin.tail y ∈ frontier U →
      ∀ i, ∀ᶠ z in 𝓝 y, H i z = 0) :
    (∫ x in U, H 0 (Fin.cons (0 : ℝ) x)) = ∫ x in U, H 0 (Fin.cons (1 : ℝ) x) := by
  classical
  -- Enclose U strictly in the spatial box.
  obtain ⟨R, hR, hsub⟩ := hc.isBounded.subset_ball_lt 0 0
  have bound (x : Space n) (hx : x ∈ U) (i : Fin n) : |x i| < R := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans_lt (mem_ball_zero_iff.mp (hsub (subset_closure hx)))
  let l : Space (n+1) := Fin.cons (0 : ℝ) (fun _ => -R)
  let r : Space (n+1) := Fin.cons (1 : ℝ) (fun _ => R)
  have hlr : l ≤ r := by
    intro i
    cases i using Fin.cases
    · simp [l, r]
    · simpa [l, r] using (neg_nonpos.mpr hR.le).trans hR.le
  let J (i : Fin (n+1)) (y : Space (n+1)) := if Fin.tail y ∈ U then H i y else 0
  let J' (i : Fin (n+1)) (y : Space (n+1)) :=
    if Fin.tail y ∈ U then fderiv ℝ (H i) y else 0
  have htail : Continuous (fun y : Space (n+1) => Fin.tail y) :=
    continuous_pi fun i => continuous_apply i.succ
  -- The extension is locally the field or locally zero, also on the frontier.
  have dJ (i : Fin (n+1)) (y : Space (n+1)) (hy : y 0 ∈ Icc (0 : ℝ) 1) :
      HasFDerivAt (J i) (J' i y) y := by
    by_cases hm : Fin.tail y ∈ U
    · rw [show J' i y = fderiv ℝ (H i) y by simp [J', hm]]
      refine (hd i y).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [htail.continuousAt.eventually (ho.eventually_mem hm)] with z h
      exact ite_eq_left h
    rw [show J' i y = 0 by simp [J', hm]]
    refine (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq ?_
    by_cases hcl : Fin.tail y ∈ closure U
    · have hfront : Fin.tail y ∈ frontier U := ⟨hcl, fun h => hm (interior_subset h)⟩
      filter_upwards [hz y hy hfront i] with z h
      simp [J, h]
    · have hout : Fin.tail y ∈ (closure U)ᶜ := hcl
      filter_upwards [htail.continuousAt.eventually
        (isClosed_closure.isOpen_compl.eventually_mem hout)] with z h
      exact ite_eq_right (fun h' => h (subset_closure h'))
  have hJ (i) : ContinuousOn (J i) (Icc l r) := by
    intro y hy
    exact (dJ i y (by simpa [l, r] using And.intro (hy.1 0) (hy.2 0))).continuousAt.continuousWithinAt
  have divJ : (fun y => ∑ i, J' i y (Pi.single i 1)) = fun _ => (0 : ℝ) := by
    funext y
    by_cases hm : Fin.tail y ∈ U
    · simpa only [J', ite_eq_left hm] using hdiv y
    · simp [J', hm]
  have h := integral_divergence_of_hasFDerivAt_off_countable' l r hlr J J'
    ∅ countable_empty hJ (by
      intro y hy i
      have hy₀ := hy.1 0 trivial
      exact dJ i y (by simpa [l, r] using And.intro hy₀.1.le hy₀.2.le))
    (by rw [divJ]; exact integrableOn_zero)
  rw [divJ, integral_zero, Fin.sum_univ_succ] at h
  -- All lateral faces miss the support.
  have side (i : Fin n) (t : ℝ) (ht : |t| = R) :
      (fun x : Space n => J i.succ (i.succ.insertNth t x)) = fun _ => 0 := by
    funext x
    refine ite_eq_right ?_
    intro hm
    have hlt := bound _ hm i
    rw [show Fin.tail (i.succ.insertNth t x : Space (n+1)) i = t from
      Fin.insertNth_apply_same .., ht] at hlt
    exact lt_irrefl _ hlt
  have sideL (i : Fin n) := side i (l i.succ) (by simp [l, abs_of_pos hR])
  have sideR (i : Fin n) := side i (r i.succ) (by simp [r, abs_of_pos hR])
  simp only [sideL, sideR, integral_zero, sub_self, Finset.sum_const_zero, add_zero] at h
  -- On each base the extended integrand restricts the integral to U.
  have face (t : ℝ) :
      (∫ x in Icc (l ∘ Fin.succ) (r ∘ Fin.succ), J 0 (Fin.cons t x)) =
        ∫ x in U, H 0 (Fin.cons t x) := by
    have hU : U ⊆ Icc (l ∘ Fin.succ) (r ∘ Fin.succ) := by
      intro x hx
      exact ⟨fun i => by simpa [l] using (abs_lt.mp (bound x hx i)).1.le,
        fun i => by simpa [r] using (abs_lt.mp (bound x hx i)).2.le⟩
    have hj : (fun x : Space n => J 0 (Fin.cons t x)) =
        U.indicator (fun x : Space n => H 0 (Fin.cons t x)) := by
      ext x
      simp [J, Set.indicator]
    rw [hj, setIntegral_indicator ho.measurableSet, inter_eq_right.mpr hU]
  simp only [Fin.succAbove_zero, Fin.insertNth_zero', face] at h
  exact (sub_eq_zero.mp h.symm).symm

/-- For a smooth homotopy, the integral of a test density times the
signed Jacobian is constant between the two bases if the pulled-back
density vanishes in a neighbourhood of the lateral boundary. -/
theorem homotopy_integral {F : Space (n+1) → Space n} {b : Space n → ℝ}
    (ho : IsOpen U) (hc : IsCompact (closure U))
    (hF : ContDiff ℝ 2 F) (hb : ContDiff ℝ 1 b)
    (hzero : ∀ y : Space (n+1), y 0 ∈ Icc (0 : ℝ) 1 → Fin.tail y ∈ frontier U →
      ∀ᶠ z in 𝓝 y, b (F z) = 0) :
    (∫ x in U, jac (fun u : Space n => F (Fin.cons (0 : ℝ) u)) x * b (F (Fin.cons (0 : ℝ) x))) =
      ∫ x in U, jac (fun u : Space n => F (Fin.cons (1 : ℝ) u)) x * b (F (Fin.cons (1 : ℝ) x)) := by
  obtain ⟨H, hd, hdiv, hz, htime⟩ := pullback hF hb
  have heq := flux_eq ho hc H hd hdiv (fun y ht hy i =>
    (hzero y ht hy).mono fun z h => hz i z h)
  simpa only [htime] using heq

end BrouwerDegree
