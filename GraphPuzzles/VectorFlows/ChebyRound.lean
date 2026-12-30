module

public import GraphPuzzles.VectorFlows.Basic
public import GraphPuzzles.SixFlow.Tutte
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Integral coordinates in the square

Theorem 19 of Gáborik, Kurz, Mazzuoccolo, Rajník and Rieg uses the
integrality assertion of their Proposition 4. We derive the case needed
here from Hoffman's integral circulation theorem. For each coordinate the
bounds fix the values already equal to ±1 and allow the remaining values
to range over the closed interval from −1 to 1.
-/

namespace GraphPuzzles.VectorFlows

open SixFlow

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {G : LoopMultigraph V E}

/-- A real circulation of absolute value at most one can be made integral
while keeping all values of absolute value one. -/
theorem round_coordinate {f : E → ℝ} (hf : IsFlow G f) (hb : ∀ e, |f e| ≤ 1) :
    ∃ g : E → ℤ, IsFlow G g ∧ ∀ e, |g e| ≤ 1 ∧ (|f e| = 1 → |g e| = 1) := by
  classical
  let l (e : E) : ℤ := if f e = 1 then 1 else -1
  let u (e : E) : ℤ := if f e = -1 then -1 else 1
  have hl (e) : (l e : ℝ) ≤ f e := by
    unfold l
    split_ifs with h
    · simp [h]
    · simpa using (abs_le.mp (hb e)).1
  have hu (e) : f e ≤ (u e : ℝ) := by
    unfold u
    split_ifs with h
    · simp [h]
    · simpa using (abs_le.mp (hb e)).2
  have hlu (e) : l e ≤ u e := by exact_mod_cast (hl e).trans (hu e)
  have cut : CutCondition G l u (fun _ => 0) := by
    intro Y
    simp only [Finset.sum_const_zero]
    suffices h : (0 : ℝ) ≤ (cap G l u Y : ℝ) by exact_mod_cast h
    have hz : (∑ v ∈ Y, SixFlow.div G f v) = 0 := Finset.sum_eq_zero fun v _ => hf v
    rw [← hz, sum_div_eq_cross, ← Finset.sum_sub_distrib, cap, Int.cast_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    unfold capTerm
    rw [Int.cast_sub]
    apply sub_le_sub
    · split_ifs <;> simp [hu]
    · split_ifs <;> simp [hl]
  obtain ⟨g, hg, hd⟩ := hoffman l u hlu (fun _ => 0) (by simp) cut
  refine ⟨g, hd, fun e => ?_⟩
  have h := hg e
  dsimp [l, u] at h
  constructor
  · rw [abs_le]
    split_ifs at h <;> omega
  · intro he
    rw [abs_eq zero_le_one]
    rcases (abs_eq zero_le_one).mp he with he | he <;> rw [he] at h <;>
      norm_num at h <;> omega

/-- Coordinates relative to the image of the standard square. -/
theorem square_coordinates {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (hX : Module.finrank ℝ X = 2) (hs : SquarePlane X)
    (hu : HasUnitFlow G X) :
    ∃ a b : E → ℝ, IsFlow G a ∧ IsFlow G b ∧ ∀ e, max |a e| |b e| = 1 := by
  obtain ⟨x, y, hxy⟩ := hs
  obtain ⟨f, hf, hunit⟩ := hu
  let T : (ℝ × ℝ) →ₗ[ℝ] X :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight x + (LinearMap.snd ℝ ℝ ℝ).smulRight y
  have hT (p : ℝ × ℝ) : ‖T p‖ = max |p.1| |p.2| := hxy _ _
  have hi : Function.Injective T := by
    intro p q hpq
    have h := hT (p - q)
    rw [map_sub, hpq, sub_self, norm_zero] at h
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp h.ge
    exact Prod.ext (sub_eq_zero.mp (abs_nonpos_iff.mp h₁))
      (sub_eq_zero.mp (abs_nonpos_iff.mp h₂))
  let S := T.linearEquivOfInjective hi (by simp [Module.finrank_prod, hX])
  let L := S.symm.toAddEquiv.toAddMonoidHom
  refine ⟨_, _, hf.map ((AddMonoidHom.fst ℝ ℝ).comp L),
    hf.map ((AddMonoidHom.snd ℝ ℝ).comp L), fun e => ?_⟩
  change max |(S.symm (f e)).1| |(S.symm (f e)).2| = 1
  rw [← hT]
  change ‖S (S.symm (f e))‖ = 1
  rw [S.apply_symm_apply, hunit]

/-- Reducing the two integral flows modulo two gives a pair of binary
flows with no common zero. -/
theorem square_binary {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (hX : Module.finrank ℝ X = 2) (hs : SquarePlane X)
    (hu : HasUnitFlow G X) :
    ∃ a b : E → ZMod 2, IsFlow G a ∧ IsFlow G b ∧ ∀ e, a e ≠ 0 ∨ b e ≠ 0 := by
  obtain ⟨a, b, ha, hb, hab⟩ := square_coordinates hX hs hu
  obtain ⟨f, hf, hf'⟩ := round_coordinate ha (fun e => (max_le_iff.mp (hab e).le).1)
  obtain ⟨g, hg, hg'⟩ := round_coordinate hb (fun e => (max_le_iff.mp (hab e).le).2)
  have hn {t : ℤ} (h : |t| = 1) : ((t : ℤ) : ZMod 2) ≠ 0 := by
    rcases (abs_eq zero_le_one).mp h with rfl | rfl <;> norm_num
  refine ⟨_, _, hf.map (Int.castAddHom (ZMod 2)), hg.map (Int.castAddHom (ZMod 2)), ?_⟩
  intro e
  rcases max_choice |a e| |b e| with h | h
  · exact .inl (hn ((hf' e).2 (h.symm.trans (hab e))))
  · exact .inr (hn ((hg' e).2 (h.symm.trans (hab e))))

end GraphPuzzles.VectorFlows
