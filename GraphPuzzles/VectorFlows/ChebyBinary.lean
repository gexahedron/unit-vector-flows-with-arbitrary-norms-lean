module

public import GraphPuzzles.VectorFlows.Incidence
public import GraphPuzzles.SixFlow.Tutte

@[expose] public section

/-!
# Three edge colours and binary flows

In a cubic graph the three nonzero pairs of residues modulo two serve
as edge colours. Each coordinate has even support. Lifting the two
coordinates to circulations and combining them with weights one and two
gives an integer four-flow.
-/

namespace GraphPuzzles.VectorFlows

open SixFlow

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {G : LoopMultigraph V E}

private theorem binary_sum (f : E → ZMod 2) (v : V) :
    SixFlow.div G f v = ∑ h : G.halfEdgesAt v, f h.val.1 := by
  simp [div_eq_sum_outward, outward, ZMod.neg_eq_self_mod_two]

private def pairColour (a b : ZMod 2) : Fin 3 :=
  if a = 0 then 0 else if b = 0 then 1 else 2

/-- At a cubic vertex the three nonzero pairs have sum zero, so their
colours are distinct. -/
private theorem colour_ne : ∀ a b c d e f : ZMod 2,
    a + c + e = 0 → b + d + f = 0 → (a ≠ 0 ∨ b ≠ 0) →
      (c ≠ 0 ∨ d ≠ 0) → (e ≠ 0 ∨ f ≠ 0) → pairColour a b ≠ pairColour c d := by
  decide

theorem colouring_of_binary (hG : Cubic G) {a b : E → ZMod 2}
    (ha : IsFlow G a) (hb : IsFlow G b) (hn : ∀ e, a e ≠ 0 ∨ b e ≠ 0) :
    ThreeEdgeColourable G := by
  refine ⟨fun e => pairColour (a e) (b e), fun v => ?_⟩
  let t : Fin 3 ≃ G.halfEdgesAt v :=
    (Fintype.equivFinOfCardEq (show Fintype.card (G.halfEdgesAt v) = 3 from hG v)).symm
  let u := fun i => (t i).val.1
  have hs {f : E → ZMod 2} (hf : IsFlow G f) : f (u 0) + f (u 1) + f (u 2) = 0 := by
    have h := hf v
    rw [binary_sum, ← t.sum_comp, Fin.sum_univ_three] at h
    exact h
  have h₀₁ := colour_ne _ _ _ _ _ _ (hs ha) (hs hb) (hn _) (hn _) (hn _)
  have hc {f : E → ZMod 2} (hf : IsFlow G f) : f (u 1) + f (u 2) + f (u 0) = 0 := by
    rw [add_comm, ← add_assoc, hs hf]
  have h₁₂ := colour_ne _ _ _ _ _ _ (hc ha) (hc hb) (hn _) (hn _) (hn _)
  have hd {f : E → ZMod 2} (hf : IsFlow G f) : f (u 2) + f (u 0) + f (u 1) = 0 := by
    rw [add_comm, ← add_assoc, hc hf]
  have h₂₀ := colour_ne _ _ _ _ _ _ (hd ha) (hd hb) (hn _) (hn _) (hn _)
  intro x y he
  obtain ⟨i, rfl⟩ := t.surjective x
  obtain ⟨j, rfl⟩ := t.surjective y
  fin_cases i <;> fin_cases j
  · rfl
  · exact (h₀₁ he).elim
  · exact (h₂₀ he.symm).elim
  · exact (h₀₁ he.symm).elim
  · rfl
  · exact (h₁₂ he).elim
  · exact (h₂₀ he).elim
  · exact (h₁₂ he.symm).elim
  · rfl

/-- Each complementary pair of colour classes has even degree at every
vertex. Two of these pairs cover the graph. -/
theorem binary_of_colouring (hG : Cubic G) (hc : ThreeEdgeColourable G) :
    ∃ a b : E → ZMod 2, IsFlow G a ∧ IsFlow G b ∧ ∀ e, a e ≠ 0 ∨ b e ≠ 0 := by
  obtain ⟨c, hc⟩ := hc
  let f (i j : Fin 3) : ZMod 2 := if j = i then 0 else 1
  have h (i : Fin 3) : IsFlow G (fun e => f i (c e)) := by
    intro v
    have hcard : Fintype.card (G.halfEdgesAt v) = Fintype.card (Fin 3) :=
      (hG v).trans (Fintype.card_fin 3).symm
    let t := Equiv.ofBijective (fun e : G.halfEdgesAt v => c e.val.1)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hc v, hcard⟩)
    rw [binary_sum]
    change (∑ e, f i (t e)) = 0
    rw [t.sum_comp]
    revert i
    decide
  refine ⟨_, _, h 0, h 1, fun e => ?_⟩
  by_cases he : c e = 0
  · right
    simp [f, he]
  · left
    simp [f, he]

/-- The four-flow used in Theorem 3.2(ii) and Corollary 4.4. -/
theorem four_of_colouring (G : LoopMultigraph V E) (hG : Cubic G)
    (hc : ThreeEdgeColourable G) : HasIntegerFlow G 4 := by
  classical
  obtain ⟨a, b, ha, hb, hn⟩ := binary_of_colouring hG hc
  obtain ⟨p, hp, hpa, hp'⟩ := tutte_lift_zmod 2 a ha
  obtain ⟨q, hq, hqb, hq'⟩ := tutte_lift_zmod 2 b hb
  refine ⟨_, hp.add (hq.zsmul 2), fun e => ?_⟩
  have hne : p e ≠ 0 ∨ q e ≠ 0 := by
    rcases hn e with h | h
    · exact .inl fun he => h (by rw [← hpa e, he, Int.cast_zero])
    · exact .inr fun he => h (by rw [← hqb e, he, Int.cast_zero])
  have hp0 := abs_lt.mp (hp' e)
  have hq0 := abs_lt.mp (hq' e)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [abs_pos, abs_lt]
  omega

end GraphPuzzles.VectorFlows
