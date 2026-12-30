module

public import GraphPuzzles.VectorFlows.Basic
public import GraphPuzzles.VectorFlows.FourCoverCore

@[expose] public section

/-!
# Testing a set of unit vectors on the complete graph of order four

For every antipodally closed set of unit vectors, Theorem 4.3 reduces
universality for graphs with a nowhere-zero four-flow to six values on
the edges of a tetrahedron. These implications hold in every dimension.
-/

namespace GraphPuzzles.VectorFlows

open SixFlow

variable {V E X : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable {G : LoopMultigraph V E} [NormedAddCommGroup X] {S : Set X}

/-- Label the triangle cyclically, followed by its three edges to vertex 3. -/
def k4 : LoopMultigraph (Fin 4) (Fin 6) :=
  ⟨![![0, 1], ![1, 2], ![2, 0], ![0, 3], ![1, 3], ![2, 3]]⟩

theorem k4_four_flow : HasIntegerFlow k4 4 := by
  refine ⟨![1, 2, 3, 2, -1, -1], ?_⟩
  unfold IsFlow SixFlow.div
  decide

/-- The three triangle values together with the origin give the points.
The other three values are their cyclic differences. -/
theorem points_of_k4 (hS : UnitSet S) (h : HasSetFlow k4 S) :
    ∃ p : Fin 4 → X, Equilateral p ∧ Differences p ⊆ S := by
  obtain ⟨f, hf, hm⟩ := h
  have ha := hf 0
  have hb := hf 1
  have hc := hf 2
  simp [SixFlow.div, k4, Fin.sum_univ_succ, sub_eq_zero] at ha hb hc
  have h₃ : f 2 - f 0 = f 3 := sub_eq_iff_eq_add'.mpr ha.symm
  have h₄ : f 0 - f 1 = f 4 := sub_eq_iff_eq_add'.mpr hb.symm
  have h₅ : f 1 - f 2 = f 5 := sub_eq_iff_eq_add'.mpr hc.symm
  let p : Fin 4 → X := ![f 0, f 1, f 2, 0]
  have hdiff : ∀ i j, i ≠ j → p i - p j ∈ S := by
    have hneg (e : Fin 6) := (hS _ (hm e)).2
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [p, h₃, h₄, h₅, hm, hneg] at hij ⊢
    all_goals rw [← neg_sub]; simp [h₃, h₄, h₅, hneg]
  refine ⟨p, fun i j hij ↦ (hS _ (hdiff i j hij)).1, ?_⟩
  rintro _ ⟨i, j, hij, rfl⟩
  exact hdiff i j hij

/-- The inclusion of the ordered differences suffices, as both directions
are available whichever way the double cover orients an edge. -/
theorem set_flow_of_four (h : HasIntegerFlow G 4)
    {p : Fin 4 → X} (hp : Differences p ⊆ S) : HasSetFlow G S := by
  obtain ⟨φ, hφ, hb⟩ := h
  obtain ⟨F, hF, hd⟩ := flow_of_four_points p φ hφ hb
  refine ⟨F, hF, fun e ↦ ?_⟩
  obtain ⟨i, j, hij, he⟩ := hd e
  exact hp ⟨i, j, hij, he.symm⟩

/-- The three equivalent conditions of Theorem 4.3. -/
theorem four_equivalence (hS : UnitSet S) :
    (Universal S ↔ HasSetFlow k4 S) ∧
      (HasSetFlow k4 S ↔ ∃ p : Fin 4 → X, Equilateral p ∧ Differences p ⊆ S) := by
  have hu {p : Fin 4 → X} (hp : Differences p ⊆ S) : Universal S := by
    intro _ _ _ _ _ _ h
    exact set_flow_of_four h hp
  refine ⟨⟨fun h ↦ h _ _ k4 k4_four_flow, fun h ↦ ?_⟩, points_of_k4 hS, ?_⟩
  · obtain ⟨_, _, hp⟩ := points_of_k4 hS h
    exact hu hp
  · rintro ⟨_, _, hp⟩
    exact set_flow_of_four k4_four_flow hp

/-- The cover construction in Corollary 4.4, for a given unit
equilateral four-point set. -/
theorem unit_of_four (h : HasIntegerFlow G 4) {p : Fin 4 → X} (hp : Equilateral p) :
    HasUnitFlow G X := by
  obtain ⟨f, hf, hm⟩ := set_flow_of_four h (Set.Subset.refl (Differences p))
  refine ⟨f, hf, fun e ↦ ?_⟩
  obtain ⟨i, j, hij, he⟩ := hm e
  rw [← he]
  exact hp i j hij

end GraphPuzzles.VectorFlows
