module

public import GraphPuzzles.Graph.Model
public import GraphPuzzles.UnitFlows.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Petersen unit flows as edge assignments

In the reference orientation end 0 is the tail and end 1 the head.
The first coordinates 0, 1, 2 index the outer cycle, spokes and inner
cycle, in the same order as the three blocks of five edges in
`LoopMultigraph.petersen`.
-/

namespace GraphPuzzles

/-- The outgoing sum minus the incoming sum. A loop occurs in both sums. -/
def LoopMultigraph.netOutflow {V I W : Type*} [Fintype V] [Fintype I] [DecidableEq V]
    [AddCommGroup W] (G : LoopMultigraph V I) (f : I → W) (v : V) : W :=
  (∑ e, if G.endAt e 0 = v then f e else 0) - ∑ e, if G.endAt e 1 = v then f e else 0

namespace UnitFlows

/-- The vertices are `(0,j) = vⱼ` and `(1,j) = wⱼ`. Each spoke is oriented
from the outer cycle towards the inner cycle. -/
def petersen : LoopMultigraph (Fin 2 × Fin 5) (Fin 3 × Fin 5) :=
  ⟨fun e => ![![(0, e.2), (0, e.2 + 1)],
              ![(0, e.2), (1, e.2)],
              ![(1, e.2), (1, e.2 + 2)]] e.1⟩

variable {N : Seminorm ℝ E} (f : Fin 3 × Fin 5 → E)

theorem netOutflow_outer (j : Fin 5) :
    petersen.netOutflow f (0, j) = f (0, j) + f (1, j) - f (0, j - 1) := by
  simp [LoopMultigraph.netOutflow, Fintype.sum_prod_type, Fin.sum_univ_three,
    petersen, ← eq_sub_iff_add_eq]

theorem netOutflow_inner (j : Fin 5) :
    petersen.netOutflow f (1, j) = f (2, j) - (f (1, j) + f (2, j - 2)) := by
  simp [LoopMultigraph.netOutflow, Fintype.sum_prod_type, Fin.sum_univ_three,
    petersen, ← eq_sub_iff_add_eq]

/-- The two cyclic difference equations express conservation at all ten vertices. -/
theorem isFlow_iff_netOutflow :
    IsFlow N (fun j => f (0, j)) (fun j => f (2, j)) (fun j => f (1, j)) ↔
      (∀ e, N (f e) = 1) ∧ ∀ v, petersen.netOutflow f v = 0 := by
  constructor
  · intro h
    constructor
    · rintro ⟨i, j⟩
      fin_cases i
      · exact (h j).1
      · exact (h j).2.2.1
      · exact (h j).2.1
    · rintro ⟨i, j⟩
      fin_cases i
      · change petersen.netOutflow f (0, j) = 0
        rw [netOutflow_outer, sub_eq_zero]
        exact (sub_eq_iff_eq_add'.mp (h j).2.2.2.1).symm
      · change petersen.netOutflow f (1, j) = 0
        rw [netOutflow_inner, sub_eq_zero]
        exact sub_eq_iff_eq_add.mp (h j).2.2.2.2
  · rintro ⟨h, hv⟩ j
    have ha := hv (0, j)
    have hb := hv (1, j)
    rw [netOutflow_outer, sub_eq_zero] at ha
    rw [netOutflow_inner, sub_eq_zero] at hb
    exact ⟨h _, h _, h _, sub_eq_iff_eq_add'.mpr ha.symm, sub_eq_iff_eq_add.mpr hb⟩

/-- Having a unit normal is equivalent to lying in a two-dimensional subspace. -/
theorem coplanar_iff_plane {C : Fin 5 → E} :
    Coplanar C ↔ ∃ H : Submodule ℝ E, Module.finrank ℝ H = 2 ∧ ∀ j, C j ∈ H := by
  constructor
  · rintro ⟨u, hu, hc⟩
    have hne : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
    refine ⟨(ℝ ∙ u)ᗮ, Submodule.finrank_add_finrank_orthogonal' ?_,
      fun j => Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hc j)⟩
    rw [finrank_span_singleton hne, finrank_euclideanSpace_fin]
  · rintro ⟨H, hd, hc⟩
    have hd' : Module.finrank ℝ Hᗮ = 1 :=
      Submodule.finrank_add_finrank_orthogonal' (by rw [hd, finrank_euclideanSpace_fin])
    have : Nontrivial Hᗮ := Module.finrank_pos_iff.mp (by rw [hd']; decide : 0 < Module.finrank ℝ Hᗮ)
    obtain ⟨u, hu⟩ := exists_norm_eq Hᗮ zero_le_one
    exact ⟨u, hu, fun j => Submodule.inner_left_of_mem_orthogonal (hc j) u.property⟩

/-- Coordinate and graph formulations of the paper's theorem agree. -/
theorem hasFlow_iff_petersen :
    HasFlow N ↔ ∃ f : Fin 3 × Fin 5 → E, (∀ e, N (f e) = 1) ∧
      (∀ v, petersen.netOutflow f v = 0) ∧
      ∃ H : Submodule ℝ E, Module.finrank ℝ H = 2 ∧ ∀ j, f (1, j) ∈ H := by
  constructor
  · rintro ⟨A, B, C, hf, hc⟩
    let g (e : Fin 3 × Fin 5) := ![A, C, B] e.1 e.2
    obtain ⟨h, hv⟩ := (isFlow_iff_netOutflow g).mp hf
    exact ⟨g, h, hv, coplanar_iff_plane.mp hc⟩
  · rintro ⟨g, hu, hv, hp⟩
    exact ⟨_, _, _, (isFlow_iff_netOutflow g).mpr ⟨hu, hv⟩, coplanar_iff_plane.mpr hp⟩

end UnitFlows
end GraphPuzzles
