module

public import GraphPuzzles.UnitFlows.Basic
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Passage to an arbitrary norm

The compact set used for the limit includes a Euclidean unit normal to
the plane of the spokes. Extracting the normal and all fifteen vectors
together keeps the plane condition closed even if the spokes become collinear.
-/

noncomputable section

namespace GraphPuzzles.UnitFlows

open Filter Metric
open scoped Topology InnerProductSpace NNReal

theorem seminorm_continuous (N : Seminorm ℝ E) : Continuous N :=
  continuousOn_univ.mp (N.convexOn.continuousOn isOpen_univ)

/-- Minimize on the auxiliary Euclidean sphere. -/
theorem exists_lowerBound (N : Seminorm ℝ E) (hN : Positive N) :
    ∃ c > (0 : ℝ), ∀ x, c * ‖x‖ ≤ N x := by
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) (seminorm_continuous N).continuousOn
  have hu' : u ≠ 0 := by
    rintro rfl
    simp at hu
  refine ⟨N u, hN u hu', fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hm : N u ≤ N (‖x‖⁻¹ • x) := hmin (by
    rw [mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hx)
  rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_eq_div] at hm
  exact (le_div_iff₀ (norm_pos_iff.mpr hx)).mp hm

theorem compact_unitBall (N : Seminorm ℝ E) (hN : Positive N) :
    IsCompact {x | N x ≤ 1} := by
  obtain ⟨c, hc, h⟩ := exists_lowerBound N hN
  refine (isCompact_closedBall (0 : E) (1 / c)).of_isClosed_subset
    (isClosed_le (seminorm_continuous N) continuous_const) ?_
  intro x hx
  rw [mem_closedBall, dist_zero_right, le_div_iff₀ hc, mul_comm]
  exact (h x).trans hx

/-- A positive Euclidean summand makes even a seminorm strictly convex. -/
theorem strict_add_euclidean (N : Seminorm ℝ E) (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    Strict (N + t • normSeminorm ℝ E) := by
  intro x y hx hy hne
  have hlt : ‖x + y‖ < ‖x‖ + ‖y‖ := by
    refine lt_of_le_of_ne (norm_add_le x y) fun heq ↦ ?_
    have hcol := norm_add_eq_iff_real.mp heq
    have hs : ‖y‖ = ‖x‖ := by
      simpa only [map_smul_eq_mul, Real.norm_of_nonneg (norm_nonneg _), hx, hy, mul_one]
        using congrArg (N + t • normSeminorm ℝ E) hcol
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    rw [hs] at hcol
    exact hne (smul_right_injective E (norm_ne_zero_iff.mpr hx0) hcol)
  change N x + (t : ℝ) * ‖x‖ = 1 at hx
  change N y + (t : ℝ) * ‖y‖ = 1 at hy
  change N (x + y) + (t : ℝ) * ‖x + y‖ < 2
  linarith [map_add_le_add N x y, mul_lt_mul_of_pos_left hlt ht]

/-- If the flow theorem holds for strictly convex norms, it holds for all norms. -/
theorem of_strict (h : ∀ M : Seminorm ℝ E, Positive M → Strict M → HasFlow M)
    (N : Seminorm ℝ E) (hN : Positive N) : HasFlow N := by
  let t (n : ℕ) : ℝ≥0 := ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have ht (n : ℕ) : 0 < (t n : ℝ) := by
    change 0 < 1 / ((n : ℝ) + 1)
    positivity
  let M (n : ℕ) := N + t n • normSeminorm ℝ E
  have hle (n : ℕ) (x : E) : N x ≤ M n x :=
    le_add_of_nonneg_right (mul_nonneg (ht n).le (norm_nonneg x))
  have hex (n : ℕ) : ∃ (A B C : Fin 5 → E) (u : E), IsFlow (M n) A B C ∧
      ‖u‖ = 1 ∧ ∀ j, ⟪u, C j⟫_ℝ = 0 := by
    obtain ⟨A, B, C, hf, u, hu⟩ := h (M n)
      (fun x hx ↦ (hN x hx).trans_le (hle n x)) (strict_add_euclidean N (t n) (ht n))
    exact ⟨A, B, C, u, hf, hu⟩
  choose A B C u hf hu hperp using hex
  let K := Set.univ.pi (fun _ : Fin 5 ↦ {x | N x ≤ 1})
  have hK : IsCompact K := isCompact_univ_pi (fun _ ↦ compact_unitBall N hN)
  let X (n : ℕ) := (A n, B n, C n, u n)
  have hX (n : ℕ) : X n ∈ K ×ˢ K ×ˢ K ×ˢ sphere (0 : E) 1 := by
    refine ⟨fun j _ ↦ (hle n _).trans (hf n j).1.le,
      fun j _ ↦ (hle n _).trans (hf n j).2.1.le,
      fun j _ ↦ (hle n _).trans (hf n j).2.2.1.le, ?_⟩
    exact mem_sphere_zero_iff_norm.mpr (hu n)
  obtain ⟨⟨a, b, c, v⟩, hv, φ, hφ, hlim⟩ :=
    (hK.prod (hK.prod (hK.prod (isCompact_sphere (0 : E) 1)))).tendsto_subseq hX
  have ha (j : Fin 5) : Tendsto (fun n ↦ A (φ n) j) atTop (𝓝 (a j)) :=
    tendsto_pi_nhds.mp hlim.fst_nhds j
  have hb (j : Fin 5) : Tendsto (fun n ↦ B (φ n) j) atTop (𝓝 (b j)) :=
    tendsto_pi_nhds.mp hlim.snd_nhds.fst_nhds j
  have hc (j : Fin 5) : Tendsto (fun n ↦ C (φ n) j) atTop (𝓝 (c j)) :=
    tendsto_pi_nhds.mp hlim.snd_nhds.snd_nhds.fst_nhds j
  have ht0 : Tendsto (fun n ↦ (t (φ n) : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have unit {f : ℕ → E} {x : E} (hx : Tendsto f atTop (𝓝 x))
      (hunit : ∀ n, M (φ n) (f n) = 1) : N x = 1 := by
    have hl := (((seminorm_continuous N).tendsto x).comp hx).add (ht0.mul hx.norm)
    rw [zero_mul, add_zero] at hl
    exact tendsto_nhds_unique_of_eventuallyEq hl tendsto_const_nhds (Eventually.of_forall hunit)
  refine ⟨a, b, c, fun j ↦ ?_, v, mem_sphere_zero_iff_norm.mp hv.2.2.2, fun j ↦ ?_⟩
  · exact ⟨unit (ha j) (fun n ↦ (hf (φ n) j).1),
      unit (hb j) (fun n ↦ (hf (φ n) j).2.1),
      unit (hc j) (fun n ↦ (hf (φ n) j).2.2.1),
      tendsto_nhds_unique_of_eventuallyEq ((ha (j - 1)).sub (ha j)) (hc j)
        (Eventually.of_forall fun n ↦ (hf (φ n) j).2.2.2.1),
      tendsto_nhds_unique_of_eventuallyEq ((hb j).sub (hb (j - 2))) (hc j)
        (Eventually.of_forall fun n ↦ (hf (φ n) j).2.2.2.2)⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (hlim.snd_nhds.snd_nhds.snd_nhds.inner (hc j))
      tendsto_const_nhds (Eventually.of_forall fun n ↦ hperp (φ n) j)

end GraphPuzzles.UnitFlows
