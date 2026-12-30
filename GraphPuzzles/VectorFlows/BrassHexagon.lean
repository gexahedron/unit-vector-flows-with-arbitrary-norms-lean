module

public import GraphPuzzles.VectorFlows.Uniform
public import GraphPuzzles.VectorFlows.StrictGeometry

@[expose] public section

/-!
# Unit hexagons in normed planes

The remaining statements of Lemma 3.3 use only the six vertices
x, y, y − x, −x, −y, x − y. In a strictly convex norm their two
neighbours on the hexagon exhaust their unit-distance neighbours.
-/

namespace GraphPuzzles.VectorFlows

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X}

private theorem unit_neighbour (hd : Module.finrank ℝ X = 2) (hx : ‖x‖ = 1) :
    ∃ y : X, ‖y‖ = 1 ∧ ‖x - y‖ = 1 := by
  obtain ⟨w, hw⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (show 1 < Module.finrank ℝ X by omega) (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))
  obtain ⟨a, b, _, hy, hxy⟩ := triangle_in_half_plane hx hw
  exact ⟨a • x + b • w, hy, hxy⟩

/-- Antipodes have opposite colours under every proper two-colouring. -/
theorem circle_antipodes (hd : Module.finrank ℝ X = 2) (c : X → Bool)
    (hc : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → ‖u - v‖ = 1 → c u ≠ c v)
    (hx : ‖x‖ = 1) : c x ≠ c (-x) := by
  obtain ⟨y, hy, hxy⟩ := unit_neighbour hd hx
  have h₁ := hc x y hx hy hxy
  have hxy' : ‖y-x‖ = 1 := by rw [norm_sub_rev, hxy]
  have h₂ := hc y (y-x) hy hxy' (by rw [sub_sub_cancel, hx])
  have h₃ := hc (y-x) (-x) hxy' (by rw [norm_neg, hx]) (by rw [sub_neg_eq_add, sub_add_cancel, hy])
  exact (by decide : ∀ a b c d : Bool, a ≠ b → b ≠ c → c ≠ d → a ≠ d) _ _ _ _ h₁ h₂ h₃

private theorem hexagon_injective (p : Fin 6 → X)
    (hu : ∀ i, ‖p i‖ = 1)
    (hd : ∀ i, ‖p i - p (i+1)‖ = 1)
    (ha : ∀ i, p (i+3) = -p i) : Function.Injective p := by
  have adj_ne (i) : p (i+1) ≠ p i := by
    intro he
    have := hd i
    rw [he, sub_self, norm_zero] at this
    exact zero_ne_one this
  have opposite (i) : p (i+1) ≠ -p i := by
    intro he
    have := hd i
    rw [he, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hu] at this
    norm_num at this
  have antipode (i) : p (i+3) ≠ p i := by
    intro he
    have hz : (2 : ℝ) • p i = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp (he.symm.trans (ha i))
    have := congrArg norm hz
    norm_num [norm_smul, hu] at this
  intro i j eq
  have cases₆ : ∀ i j : Fin 6, i = j ∨ i = j+1 ∨ j = i+1 ∨ i = j+3 ∨
      j+3 = i+1 ∨ i+3 = j+1 := by decide
  rcases cases₆ i j with e | e | e | e | e | e
  · exact e
  · exact (adj_ne j (by rw [← e, eq])).elim
  · exact (adj_ne i (by rw [← e, eq])).elim
  · exact (antipode j (by rw [← e, eq])).elim
  · exact (opposite i (by rw [← e, ha, eq])).elim
  · exact (opposite j (by rw [← e, ha, eq])).elim

/-- The component at any unit vector is a six-cycle in the strict case.
The last equivalence identifies all neighbours in the entire circle. -/
theorem strict_hexagon [FiniteDimensional ℝ X] (hd : Module.finrank ℝ X = 2)
    (hs : StrictNorm X) (hx : ‖x‖ = 1) :
    ∃ p : Fin 6 → X, Function.Injective p ∧ p 0 = x ∧ ∀ i, ‖p i‖ = 1 ∧
      ∀ z, (‖z‖ = 1 ∧ ‖p i - z‖ = 1) ↔ z = p (i+1) ∨ z = p (i-1) := by
  obtain ⟨y, hy, hxy⟩ := unit_neighbour hd hx
  have hyx : ‖y - x‖ = 1 := by rw [norm_sub_rev, hxy]
  let p : Fin 6 → X := ![x, y, y-x, -x, -y, x-y]
  have hu (i) : ‖p i‖ = 1 := by
    fin_cases i <;> simp [p, hx, hy, hxy, hyx]
  have ha (i) : p (i+3) = -p i := by
    fin_cases i <;> norm_num [p, Fin.reduceAdd]
  have recEq (i) : p i - p (i+1) = p (i-1) := by
    fin_cases i <;> norm_num [p, Fin.reduceAdd, Fin.reduceSub] <;> abel
  have hn (i) : ‖p i - p (i+1)‖ = 1 := by rw [recEq, hu]
  refine ⟨p, hexagon_injective p hu hn ha, rfl, fun i => ⟨hu i, fun z => ?_⟩⟩
  constructor
  · rintro ⟨hz, hiz⟩
    rw [← recEq i]
    exact strict_two_choices hd hs (norm_ne_zero_iff.mp ((hu i).trans_ne one_ne_zero))
      (hu _) (hn _) hz hiz
  · rintro (rfl | rfl)
    · exact ⟨hu _, hn i⟩
    · exact ⟨hu _, by rw [← recEq i, sub_sub_cancel, hu]⟩

end GraphPuzzles.VectorFlows
