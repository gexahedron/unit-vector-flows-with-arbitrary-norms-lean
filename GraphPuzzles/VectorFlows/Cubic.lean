module

public import GraphPuzzles.VectorFlows.Incidence
public import GraphPuzzles.SixFlow.Tutte
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Three-flows on cubic graphs

The two classes of a bipartition determine opposite residues modulo three.
Conversely, the three nonzero outward residues at each vertex must agree.
We count both incidences of a loop throughout.
-/

namespace GraphPuzzles.VectorFlows

open SixFlow

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

private def residue (b : Bool) : ZMod 3 := if b then 1 else -1

private theorem residue_triple : ∀ a b c : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    a + b + c = 0 → ∃ d : Bool, a = residue d ∧ b = residue d ∧ c = residue d := by
  decide

private theorem colour_at_vertex (G : LoopMultigraph V E) (hg : Cubic G)
    {f : E → ZMod 3} (hf : IsFlow G f) (hn : ∀ e, f e ≠ 0) (v : V) :
    ∃ b : Bool, ∀ h : G.halfEdgesAt v, outward f h.val = residue b := by
  let t : Fin 3 ≃ G.halfEdgesAt v := (Fintype.equivFinOfCardEq (hg v)).symm
  have hn' (i : Fin 3) : outward f (t i).val ≠ 0 := by
    unfold outward
    split_ifs
    · exact hn _
    · exact neg_ne_zero.mpr (hn _)
  have hs := hf v
  rw [div_eq_sum_outward, ← t.sum_comp, Fin.sum_univ_three] at hs
  obtain ⟨b, h0, h1, h2⟩ := residue_triple _ _ _ (hn' 0) (hn' 1) (hn' 2) hs
  refine ⟨b, fun h ↦ ?_⟩
  obtain ⟨i, rfl⟩ := t.surjective h
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Theorem 3.2(i), the equivalence between bipartiteness and a nowhere-zero
integer three-flow for cubic graphs. -/
theorem bipartite_iff_three (G : LoopMultigraph V E) (hg : Cubic G) :
    Bipartite G ↔ HasIntegerFlow G 3 := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    let f : E → ZMod 3 := fun e ↦ residue (c (G.endAt e 0))
    have hout (h : E × Fin 2) : outward f h = residue (c (G.vertex h)) := by
      obtain ⟨e, i⟩ := h
      fin_cases i
      · rfl
      · change -residue (c (G.endAt e 0)) = residue (c (G.endAt e 1))
        exact (by decide : ∀ a b : Bool, a ≠ b → -residue a = residue b) _ _ (hc e)
    have hf : IsFlow G f := by
      intro v
      have hcard : Fintype.card (G.halfEdgesAt v) = 3 := hg v
      rw [div_eq_sum_outward]
      have hval (h : G.halfEdgesAt v) : outward f h.val = residue (c v) := by
        rw [hout, h.property]
      simp only [hval, Finset.sum_const, Finset.card_univ, hcard]
      exact (by decide : ∀ x : ZMod 3, (3 : ℕ) • x = 0) _
    obtain ⟨φ, hφ, hmod, hb⟩ := tutte_lift_zmod 3 f hf
    refine ⟨φ, hφ, fun e ↦ ⟨abs_pos.mpr ?_, hb e⟩⟩
    intro he
    have hne : f e ≠ 0 := (by decide : ∀ b : Bool, residue b ≠ 0) _
    exact hne (by rw [← hmod, he, Int.cast_zero])
  · rintro ⟨φ, hφ, hb⟩
    let f := fun e ↦ (φ e : ZMod 3)
    have hf : IsFlow G f := hφ.map (Int.castAddHom (ZMod 3))
    have hn (e) : f e ≠ 0 := by
      intro he
      have hd : ((3 : ℕ) : ℤ) ∣ φ e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
      exact (abs_pos.mp (hb e).1) (Int.eq_zero_of_abs_lt_dvd hd (hb e).2)
    choose c hc using colour_at_vertex G hg hf hn
    refine ⟨c, fun e he ↦ ?_⟩
    have h0 : f e = residue (c (G.endAt e 0)) := hc _ ⟨(e, 0), rfl⟩
    have h1 : -f e = residue (c (G.endAt e 1)) := hc _ ⟨(e, 1), rfl⟩
    rw [he] at h0
    exact (by decide : ∀ x : ZMod 3, x ≠ 0 → -x ≠ x) _ (hn e) (h1.trans h0.symm)

end GraphPuzzles.VectorFlows
