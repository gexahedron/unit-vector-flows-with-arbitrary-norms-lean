module

public import GraphPuzzles.VectorFlows.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Strict inequality in Corollary 3.6

Absence of a unit flow leaves a positive gap above 2 by compactness.
For finite p > 1, strict convexity follows by applying the scalar
inequality for the p-th power of the absolute value in each coordinate.
-/

namespace GraphPuzzles.VectorFlows

open SixFlow Filter Metric
open scoped ENNReal Topology

variable {V E X : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  {G : LoopMultigraph V E} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Every feasible parameter r is bounded below by the same number greater than 2. -/
theorem gap_of_no_unit (hn : ¬ HasUnitFlow G X) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (r : ℝ) (f : E → X), IsFlow G f →
      (∀ e, 1 ≤ ‖f e‖ ∧ ‖f e‖ ≤ r - 1) → 2 + ε ≤ r := by
  by_contra! h
  have hex (n : ℕ) : ∃ f : E → X, IsFlow G f ∧ ∀ e,
      1 ≤ ‖f e‖ ∧ ‖f e‖ ≤ 1 + 1 / ((n : ℝ) + 1) := by
    obtain ⟨r,f,hf,hb,hr⟩ := h (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨f,hf,fun e => ⟨(hb e).1, (hb e).2.trans (by linarith)⟩⟩
  choose f hf hb using hex
  have hK : IsCompact (Set.univ.pi (fun _ : E => closedBall (0 : X) 2)) :=
    isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  have hk (n : ℕ) : f n ∈ Set.univ.pi (fun _ : E => closedBall (0 : X) 2) := by
    intro e _
    rw [mem_closedBall, dist_zero_right]
    refine (hb n e).2.trans ?_
    have ht := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (by simp : (1 : ℝ) ≤ n + 1)
    linarith
  obtain ⟨g,_,φ,hφ,hlim⟩ := hK.tendsto_subseq hk
  apply hn
  refine ⟨g, fun v => ?_, fun e => ?_⟩
  · have hc (i : Fin 2) : Continuous fun F : E → X =>
        ∑ e, if G.endAt e i = v then F e else 0 := by
      refine continuous_finsetSum _ (fun e _ => ?_)
      by_cases h : G.endAt e i = v
      · simpa only [h, ite_true] using (continuous_apply e : Continuous fun F : E → X => F e)
      · simp only [ite_eq_right h]; exact continuous_const
    have d : Continuous fun F : E → X => SixFlow.div G F v := (hc 0).sub (hc 1)
    exact tendsto_nhds_unique_of_eventuallyEq ((d.tendsto g).comp hlim) tendsto_const_nhds
      (Eventually.of_forall fun n => hf (φ n) v)
  · have he : Tendsto (fun n => ‖f (φ n) e‖) atTop (𝓝 ‖g e‖) :=
      (tendsto_pi_nhds.mp hlim e).norm
    have ht : Tendsto (fun n => 1 + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    rw [add_zero] at ht
    exact le_antisymm (le_of_tendsto_of_tendsto he ht (Eventually.of_forall fun n => (hb (φ n) e).2))
      (ge_of_tendsto he (Eventually.of_forall fun n => (hb (φ n) e).1))

private theorem scalar_mid_lt {q : ℝ} (hq : 1 < q) {x y : ℝ} (h : x ≠ y) :
    ‖(1/2 : ℝ) * (x+y)‖ ^ q < (1/2 : ℝ) * ‖x‖ ^ q + (1/2 : ℝ) * ‖y‖ ^ q := by
  by_cases he : ‖x‖ = ‖y‖
  · have hz : x ≠ 0 := by
      rintro rfl
      simp only [norm_zero, eq_comm, norm_eq_zero] at he
      exact h he.symm
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at he
    have hx := (abs_eq_abs.mp he).resolve_left h
    rw [show x+y = 0 by rw [hx, neg_add_cancel], mul_zero, norm_zero,
      Real.zero_rpow (by linarith : q ≠ 0)]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _))
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg y) _))
  · refine lt_of_le_of_lt (Real.rpow_le_rpow (norm_nonneg _)
      (show ‖(1/2 : ℝ) * (x+y)‖ ≤ 1/2 * ‖x‖ + 1/2 * ‖y‖ by
        rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
        linarith [norm_add_le x y]) (by linarith : 0 ≤ q)) ?_
    exact (strictConvexOn_rpow hq).2 (norm_nonneg x) (norm_nonneg y) he
      (show (0 : ℝ) < 1/2 by norm_num) (show (0 : ℝ) < 1/2 by norm_num) (by norm_num)

theorem strict_piLp_plane (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hfin : p < ∞) :
    StrictNorm (PiLp p (fun _ : Fin 2 => ℝ)) := by
  have hq : 1 < p.toReal := by
    simpa using (ENNReal.toReal_strict_mono hfin.ne hp)
  have hq' := zero_lt_one.trans hq
  have power (u : PiLp p (fun _ : Fin 2 => ℝ)) :
      ‖u‖ ^ p.toReal = ∑ i, ‖u i‖ ^ p.toReal := by
    rw [PiLp.norm_eq_sum hq', one_div]
    exact Real.rpow_inv_rpow
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (u i)) _) hq'.ne'
  intro x y hx hy hne
  let z := (1/2 : ℝ) • (x+y)
  have hlt : ‖z‖ ^ p.toReal < (1:ℝ) ^ p.toReal := by
    rw [power]
    calc
      _ < ∑ i, ((1/2 : ℝ) * ‖x i‖ ^ p.toReal + (1/2 : ℝ) * ‖y i‖ ^ p.toReal) := by
        apply Finset.sum_lt_sum
        · intro i _
          by_cases h : x i = y i
          · change ‖(1/2 : ℝ) * (x i + y i)‖ ^ p.toReal ≤ _
            rw [h, show (1/2 : ℝ) * (y i + y i) = y i by ring]
            linarith
          · exact (scalar_mid_lt hq h).le
        · have : ∃ i, x i ≠ y i := by
            by_contra! h
            exact hne (by ext i; exact h i)
          obtain ⟨i,hi⟩ := this
          exact ⟨i, Finset.mem_univ _, scalar_mid_lt hq hi⟩
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← power, ← power, hx, hy]
        ring
  have hz := (Real.rpow_lt_rpow_iff (norm_nonneg z) zero_le_one hq').mp hlt
  rw [show z = (1/2 : ℝ) • (x+y) by rfl, norm_smul, Real.norm_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 1/2)] at hz
  linarith

theorem dim_piLp_plane (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Module.finrank ℝ (PiLp p (fun _ : Fin 2 => ℝ)) = 2 := by
  simpa using Module.finrank_eq_card_basis (PiLp.basisFun p ℝ (Fin 2))

/-- The gap in Corollary 3.6 for each real exponent between one and infinity. -/
theorem piLp_gap (h : ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y], Module.finrank ℝ Y = 2 → StrictNorm Y → ¬ HasUnitFlow G Y)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hfin : p < ∞) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (r : ℝ) (f : E → PiLp p (fun _ : Fin 2 => ℝ)), IsFlow G f →
      (∀ e, 1 ≤ ‖f e‖ ∧ ‖f e‖ ≤ r - 1) → 2 + ε ≤ r :=
  gap_of_no_unit (h _ (dim_piLp_plane p) (strict_piLp_plane p hp hfin))

end GraphPuzzles.VectorFlows
