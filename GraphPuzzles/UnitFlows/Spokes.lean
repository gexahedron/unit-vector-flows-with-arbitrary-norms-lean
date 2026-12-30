module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-!
# The spoke span in Theorem 5.1

Summing the five outer conservation equations gives zero total spoke value.
On a line, the only unit vectors are a pair of opposites. A zero sum would
therefore require equally many spokes of each sign.
-/

namespace GraphPuzzles.UnitFlows

theorem spoke_sum_zero {V : Type*} [AddCommGroup V] (A C : Fin 5 → V)
    (h : ∀ j, A (j - 1) - A j = C j) : ∑ j, C j = 0 := by
  have shift : (∑ j, A (j - 1)) = ∑ j, A j := Equiv.sum_comp (Equiv.subRight 1) A
  simp_rw [← h, Finset.sum_sub_distrib, shift, sub_self]

theorem spoke_span_finrank {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (N : Seminorm ℝ V) (c : Fin 5 → V) (hu : ∀ j, N (c j) = 1) (hs : ∑ j, c j = 0)
    (H : Submodule ℝ V) (hH : Module.finrank ℝ H = 2) (hc : ∀ j, c j ∈ H) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range c)) = 2 := by
  classical
  let S := Submodule.span ℝ (Set.range c)
  have hcS (j) : c j ∈ S := Submodule.subset_span (Set.mem_range_self j)
  have hSH : S ≤ H := Submodule.span_le.mpr (Set.range_subset_iff.mpr hc)
  refine le_antisymm ((Submodule.finrank_mono hSH).trans hH.le) ?_
  by_contra! h
  have h0 : c 0 ≠ 0 := by
    intro hz
    simpa [hz] using hu 0
  have line : ℝ ∙ c 0 = S := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (hcS 0))
    rw [finrank_span_singleton h0]
    exact Nat.le_of_lt_succ h
  let k (j) : ℕ := if c j = c 0 then 1 else 0
  have signs (j) : ((2 : ℝ) * k j - 1) • c 0 = c j := by
    by_cases hj : c j = c 0
    · simp [k, hj, show (2 : ℝ) - 1 = 1 by rw [sub_eq_iff_eq_add, one_add_one_eq_two]]
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (line.symm ▸ hcS j : c j ∈ ℝ ∙ c 0)
    have hr' := hu j
    rw [← hr, map_smul_eq_mul, hu 0, Real.norm_eq_abs, mul_one] at hr'
    rcases (abs_eq zero_le_one).mp hr' with rfl | rfl
    · exact (hj (by simpa using hr.symm)).elim
    · simpa [k, hj] using hr
  have hz : (∑ j, ((2 : ℝ) * k j - 1)) • c 0 = 0 := by
    rw [Finset.sum_smul]
    simpa only [signs] using hs
  have he := (smul_eq_zero.mp hz).resolve_right h0
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin, mul_one, sub_eq_zero] at he
  have hi : 2 * ∑ j, k j = 5 := by exact_mod_cast he
  omega

end GraphPuzzles.UnitFlows
