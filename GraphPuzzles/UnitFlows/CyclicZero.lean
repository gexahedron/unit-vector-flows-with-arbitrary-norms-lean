module

public import GraphPuzzles.UnitFlows.Square
public import GraphPuzzles.UnitFlows.Obstruction
public import GraphPuzzles.UnitFlows.Collar

@[expose] public section

/-!
# The relative cyclic obstruction

The action fixes the square of heights pointwise. At sufficiently fine
subdivision the sign conditions on its sides give an edge count of one.
If the map missed zero, we could compute the same count on the boundary
of a sequence of cones. Cyclic transfer would then make it zero modulo
five. Only the last filling needs values away from the equivariant region.
-/

namespace GraphPuzzles.UnitFlows

open Filter Topology

theorem turn_five (x : X) : turn (turn (turn (turn (turn x)))) = x := by
  have ht : ((ω ^ 2)⁻¹) ^ 5 = 1 := by
    rw [inv_pow, ← pow_mul, Nat.mul_comm, pow_mul, ω_pow_five, one_pow, inv_one]
  have h (z u : ℂ) (hu : u ^ 5 = 1) : u * (u * (u * (u * (u * z)))) = z := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    simpa only [pow_succ, pow_zero, one_mul] using congrArg (· * z) hu
  have hj : ∀ i : Fin 5, i+2+2+2+2+2 = i := by decide
  simp only [turn, LinearMap.coe_mk, AddHom.coe_mk, hj, h _ _ ht, h _ _ ω_pow_five]

theorem turn_pole (u v : ℝ) : turn (pole u v) = pole u v := by
  simp [pole, turn]
  rfl

theorem cyclic_zero (F : X → Y) (hf : Continuous F)
    (hp : ∀ u v : ℝ, max |u| |v| = 1 → ∃ a b : ℝ,
      F (pole u v) = (0, fun _ => a, fun _ => b) ∧ signOK u a ∧ signOK v b)
    (ht : ∀ n : ℕ, n ≤ 10 → ∀ l, Chains.Support turn apex
      (pole (-1) (-1)) (pole 1 (-1)) (pole 1 1) (pole (-1) 1) n l →
      ∀ x ∈ convexHull ℝ {y | y ∈ apex n :: l}, ∀ i : ℕ,
        F (turn (turn^[i] x)) = turnY (F (turn^[i] x))) :
    ∃ x, F x = 0 := by
  by_contra! hn
  let L := fun x => lab (F x)
  have loc (x : X) : ∃ s, labelData.good s ∧ ∀ᶠ z in 𝓝 x, L z ∈ s := by
    obtain ⟨s,hg,hs⟩ := lab_nhds (F x) (hn x)
    exact ⟨s,hg,hf.continuousAt.eventually hs⟩
  have hz := obstruction_sd labelData turn turn_five
    (turn_pole (-1) (-1)) (turn_pole 1 (-1)) (turn_pole 1 1) (turn_pole (-1) 1)
    apex (labelData_rot_fixed true true) (labelData_rot_fixed false true) L
  have he := hz (by
    intro n _ h₁ l hl x hx i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact (congrArg lab (ht n h₁ l hl x hx i)).trans (lab_rot _)) (by
    intro n _ _ l hl
    simpa only [List.length_cons, hl.length, Nat.add_assoc] using
      eventually_good labelData L loc (apex n :: l))
  obtain ⟨_, hzero, hone⟩ := (he.and (square_count F hf hn hp)).exists
  exact (by decide : (0 : K) ≠ 1) (hzero.symm.trans hone)

end GraphPuzzles.UnitFlows
