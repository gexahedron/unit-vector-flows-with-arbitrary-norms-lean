module

public import GraphPuzzles.Degree.Integral
public import GraphPuzzles.Degree.Flux
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Module

@[expose] public section

/-!
# Comparing regular approximations

The straight segment between two close approximations misses a whole
neighbourhood of zero on the boundary. One smooth test function can
therefore be used for both signed counts and throughout the homotopy.
-/

namespace BrouwerDegree

open MeasureTheory Filter
open scoped Topology

variable {n : ℕ} {U : Set (Space n)} {f g k : Space n → Space n} {ε : ℝ}

private theorem test_function (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ b : Space n → ℝ, ContDiff ℝ 1 b ∧ (0 < ∫ y, b y) ∧ ∀ y, r ≤ ‖y‖ → b y = 0 := by
  obtain ⟨b, hs, hc, hb, hi, h0⟩ :=
    exists_contDiff_tsupport_subset (n := 1) (Metric.ball_mem_nhds (0 : Space n) hr)
  refine ⟨b, hb, hb.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc
    (fun x => (hi (Set.mem_range_self x)).1) (show b 0 ≠ 0 by rw [h0]; exact one_ne_zero), ?_⟩
  intro y hy
  by_contra hn
  have hlt : dist y 0 < r := hs (subset_tsupport b (show y ∈ Function.support b from hn))
  exact hy.not_gt (by rwa [dist_zero_right] at hlt)

private theorem segment_bound (a b c : Space n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ha : 2 * ε ≤ ‖a‖) (hb : dist a b < ε) (hc : dist a c < ε) :
    ε ≤ ‖(1 - t) • b + t • c‖ := by
  let v := (1 - t) • b + t • c
  have hv : a - v = (1 - t) • (a - b) + t • (a - c) := by unfold v; module
  have hi : ‖a - v‖ ≤ ε := by
    rw [hv]
    refine (norm_add_le _ _).trans ?_
    have h₁ := sub_nonneg.mpr ht.2
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h₁, Real.norm_of_nonneg ht.1]
    rw [dist_eq_norm] at hb hc
    linarith [mul_le_mul_of_nonneg_left hb.le h₁, mul_le_mul_of_nonneg_left hc.le ht.1]
  change ε ≤ ‖v‖
  linarith [norm_sub_norm_le a v]

private theorem segment (hg : Regular U g) (hk : Regular U k)
    (hb : ∀ x ∈ frontier U, 2 * ε ≤ ‖f x‖) (h₁ : Near U f g ε) (h₂ : Near U f k ε) :
    ∃ F : Space (n+1) → Space n, ContDiff ℝ 2 F ∧
      (∀ x : Space n, F (Fin.cons (0 : ℝ) x) = g x) ∧
      (∀ x : Space n, F (Fin.cons (1 : ℝ) x) = k x) ∧
      ∀ y : Space (n+1), y 0 ∈ Set.Icc (0 : ℝ) 1 → Fin.tail y ∈ frontier U → ε ≤ ‖F y‖ := by
  have htime : ContDiff ℝ 2 (fun z : Space (n+1) => z 0) := contDiff_apply ℝ _ _
  have hx : ContDiff ℝ 2 (fun z : Space (n+1) => (Fin.tail z : Space n)) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ _ i.succ
  refine ⟨fun z => (1 - z 0) • g (Fin.tail z) + z 0 • k (Fin.tail z),
    ((contDiff_const.sub htime).smul (hg.smooth.comp hx)).add (htime.smul (hk.smooth.comp hx)),
    fun x => ?_, fun x => ?_, fun y ht hy => ?_⟩
  · simp
  · simp
  · exact segment_bound _ _ _ ht (hb _ hy) (h₁ _ (frontier_subset_closure hy))
      (h₂ _ (frontier_subset_closure hy))

/-- Uniformly close regular approximations give the same signed count. -/
theorem counts_agree (hg : Regular U g) (hk : Regular U k) (he : 0 < ε)
    (hb : ∀ x ∈ frontier U, 2 * ε ≤ ‖f x‖) (h₁ : Near U f g ε) (h₂ : Near U f k ε) :
    count U g = count U k := by
  obtain ⟨F, hF, h₀, h₁', hside⟩ := segment hg hk hb h₁ h₂
  obtain ⟨a, ha, hga⟩ := hg.integral_count
  obtain ⟨c, hc, hkc⟩ := hk.integral_count
  let r := min (ε / 2) (min a c)
  obtain ⟨b, hb', hpos, hs⟩ := test_function n
    (show 0 < r from lt_min (half_pos he) (lt_min ha hc))
  have hz : ∀ y : Space (n+1), y 0 ∈ Set.Icc (0 : ℝ) 1 → Fin.tail y ∈ frontier U →
      ∀ᶠ z in 𝓝 y, b (F z) = 0 := by
    intro y ht hy
    have hlt : r < ‖F y‖ :=
      (min_le_left _ _).trans_lt ((half_lt_self he).trans_le (hside y ht hy))
    exact ((hF.continuous.norm.continuousAt).eventually
      (lt_mem_nhds hlt)).mono fun z hz => hs _ (le_of_lt hz)
  have heq := homotopy_integral hg.isOpen hg.compact hF hb' hz
  simp only [h₀, h₁'] at heq
  rw [hga b hb'.continuous (fun y hy => hs y
    ((min_le_right _ _).trans ((min_le_left _ _).trans hy))),
    hkc b hb'.continuous (fun y hy => hs y
    ((min_le_right _ _).trans ((min_le_right _ _).trans hy)))] at heq
  exact Int.cast_injective (α := ℝ) (mul_right_cancel₀ hpos.ne' heq)

end BrouwerDegree
