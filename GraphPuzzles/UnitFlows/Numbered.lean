module

public import GraphPuzzles.UnitFlows.Graph
public import GraphPuzzles.Graph.Petersen

@[expose] public section

/-! # Relabelling the two cycles in the library's numbering -/

namespace GraphPuzzles.UnitFlows

abbrev vertexIndex : Fin 2 × Fin 5 ≃ Fin 10 := finProdFinEquiv
abbrev edgeIndex : Fin 3 × Fin 5 ≃ Fin 15 := finProdFinEquiv

/-- Both numbered ends of every directed edge agree. -/
theorem numbered_ends : ∀ (e : Fin 3 × Fin 5) (k : Fin 2),
    LoopMultigraph.petersen.endAt (edgeIndex e) k = vertexIndex (petersen.endAt e k) := by
  decide

theorem numbered_outflow {W : Type*} [AddCommGroup W] (f : Fin 3 × Fin 5 → W)
    (v : Fin 2 × Fin 5) :
    LoopMultigraph.petersen.netOutflow (f ∘ edgeIndex.symm) (vertexIndex v) =
      petersen.netOutflow f v := by
  unfold LoopMultigraph.netOutflow
  rw [← edgeIndex.sum_comp, ← edgeIndex.sum_comp (fun e =>
    if LoopMultigraph.petersen.endAt e 1 = vertexIndex v then (f ∘ edgeIndex.symm) e else 0)]
  simp only [numbered_ends, Equiv.apply_eq_iff_eq, Function.comp_apply, Equiv.symm_apply_apply]

/-- The spokes are the five consecutive edges numbered 5 through 9. -/
theorem spoke_index (j : Fin 5) : (edgeIndex (1, j)).val = 5 + j.val := by
  revert j
  decide

theorem numbered_flow {N : Seminorm ℝ E} (h : HasFlow N) :
    ∃ f : Fin 15 → E, (∀ e, N (f e) = 1) ∧
      (∀ v, LoopMultigraph.petersen.netOutflow f v = 0) ∧
      ∃ H : Submodule ℝ E, Module.finrank ℝ H = 2 ∧
        ∀ j : Fin 5, f (edgeIndex (1, j)) ∈ H := by
  obtain ⟨g, hu, hv, H, hH, hc⟩ := hasFlow_iff_petersen.mp h
  refine ⟨g ∘ edgeIndex.symm, fun _ => hu _, ?_, H, hH, ?_⟩
  · intro w
    obtain ⟨v, rfl⟩ := vertexIndex.surjective w
    rw [numbered_outflow, hv]
  · intro j
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hc j

end GraphPuzzles.UnitFlows
