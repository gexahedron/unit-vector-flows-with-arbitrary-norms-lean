module

public import GraphPuzzles.VectorFlows.Basic

@[expose] public section

/-! # The conservation equation in terms of incident half-edges -/

namespace GraphPuzzles.VectorFlows

open SixFlow

variable {V E A : Type*} [Fintype V] [Fintype E] [DecidableEq V] [AddCommGroup A]

/-- At each end of an edge, take the value directed away from that vertex. -/
def outward (f : E → A) (h : E × Fin 2) : A := if h.2 = 0 then f h.1 else -f h.1

theorem div_eq_sum_outward (G : LoopMultigraph V E) (f : E → A) (v : V) :
    SixFlow.div G f v = ∑ h : G.halfEdgesAt v, outward f h.val := by
  change SixFlow.div G f v = ∑ h : {h : E × Fin 2 // G.vertex h = v}, outward f h.val
  rw [← Finset.sum_subtype (Finset.univ.filter fun h : E × Fin 2 ↦ G.vertex h = v) (by simp)
    (outward f), Finset.sum_filter, Fintype.sum_prod_type, SixFlow.div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fin.sum_univ_two]
  simp only [LoopMultigraph.vertex, outward, sub_eq_add_neg, ↓reduceIte, one_ne_zero]
  split_ifs <;> simp

end GraphPuzzles.VectorFlows
