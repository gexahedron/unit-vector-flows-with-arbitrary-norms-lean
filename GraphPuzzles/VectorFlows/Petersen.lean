module

public import GraphPuzzles.UnitFlows.Existence
public import GraphPuzzles.UnitFlows.Numbered
public import GraphPuzzles.UnitFlows.Spokes
public import GraphPuzzles.VectorFlows.Basic

@[expose] public section

/-!
# Theorem 5.1

The two cyclic conservation equations are exactly those for the orientation
in Section 5. The common plane supplied by compactness equals the span of
the spokes by the odd-cardinality argument.
-/

namespace GraphPuzzles.VectorFlows

open UnitFlows

/-- Theorem 5.1 in the orientation of the paper. -/
theorem petersen_spokes (N : Seminorm ℝ E) (hN : ∀ x, x ≠ 0 → 0 < N x) :
    ∃ A B C : Fin 5 → E, (∀ j, N (A j) = 1 ∧ N (B j) = 1 ∧ N (C j) = 1 ∧
      A (j - 1) - A j = C j ∧ B j - B (j - 2) = C j) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range C)) = 2 := by
  obtain ⟨A, B, C, hf, hp⟩ := hasFlow N hN
  obtain ⟨H, hH, hc⟩ := coplanar_iff_plane.mp hp
  exact ⟨A, B, C, hf, spoke_span_finrank N C (fun j => (hf j).2.2.1)
    (spoke_sum_zero A C (fun j => (hf j).2.2.2.1)) H hH hc⟩

/-- Theorem 5.1 on the fifteen numbered edges in any three-dimensional space.
The spokes are edges 5 through 9. -/
theorem petersen_numbered (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (hX : Module.finrank ℝ X = 3) :
    ∃ f : Fin 15 → X, SixFlow.IsFlow LoopMultigraph.petersen f ∧ (∀ e, ‖f e‖ = 1) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : Fin 5 => f (edgeIndex (1, j)))) = 2 := by
  let T : E ≃ₗ[ℝ] X := LinearEquiv.ofFinrankEq E X (by rw [hX, finrank_euclideanSpace_fin])
  let N := (normSeminorm ℝ X).comp T.toLinearMap
  have hn (x : E) (hx : x ≠ 0) : 0 < N x :=
    norm_pos_iff.mpr (show T x ≠ 0 from fun h => hx (T.injective (h.trans T.map_zero.symm)))
  obtain ⟨A, B, C, hf, hr⟩ := petersen_spokes N hn
  let g (e : Fin 3 × Fin 5) := ![A, C, B] e.1 e.2
  obtain ⟨hu, hv⟩ := (isFlow_iff_netOutflow g).mp hf
  have hg : SixFlow.IsFlow LoopMultigraph.petersen (g ∘ edgeIndex.symm) := by
    intro w
    obtain ⟨v, rfl⟩ := vertexIndex.surjective w
    exact (numbered_outflow g v).trans (hv v)
  refine ⟨_, hg.map T.toLinearMap.toAddMonoidHom, fun _ => hu _, ?_⟩
  have hsp : (fun j : Fin 5 => T.toLinearMap.toAddMonoidHom ((g ∘ edgeIndex.symm)
      (edgeIndex (1,j)))) = T.toLinearMap ∘ C := by
    funext j
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rfl
  rw [hsp, Set.range_comp, ← Submodule.map_span, T.finrank_map_eq, hr]

end GraphPuzzles.VectorFlows
