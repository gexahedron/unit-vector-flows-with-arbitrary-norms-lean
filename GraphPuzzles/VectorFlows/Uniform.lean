module

public import GraphPuzzles.VectorFlows.Basic
public import GraphPuzzles.SixFlow.Seymour
public import GraphPuzzles.SixFlow.Thomassen
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# The annulus bound and the substitution for three-flows

With a fixed reference orientation, membership up to sign encodes the freedom
to reverse an edge. The two projections of Seymour's product flow supply the
two supports in Lemma 2.4. We lift each projection and apply Thomassen's
decomposition to the three-flow before making the vector substitution.
-/

namespace GraphPuzzles.VectorFlows

open SixFlow

section Geometry

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem norm_double {u : X} (hu : ‖u‖ = 1) : ‖u + u‖ = 2 := by
  rw [← two_smul ℝ, norm_smul, hu]
  norm_num

private theorem norm_radial {x : X} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

/-- Lemma 2.2, with the half-plane specified by a second direction.
Radially project the broken line from u through w to −u onto the unit circle. -/
theorem triangle_in_half_plane {u w : X} (hu : ‖u‖ = 1)
    (hw : LinearIndependent ℝ ![u, w]) :
    ∃ a b : ℝ, 0 < b ∧ ‖a • u + b • w‖ = 1 ∧ ‖u - (a • u + b • w)‖ = 1 := by
  let p : ℝ → X := fun t ↦ (-t) • u + (1 - |t|) • w
  have hp (t : ℝ) : p t ≠ 0 := by
    intro ht
    have hc := Fintype.linearIndependent_iff.mp hw ![-t, 1 - |t|] (by
      simpa [Fin.sum_univ_two, p] using ht)
    have h0 : -t = 0 := hc 0
    have h1 : 1 - |t| = 0 := hc 1
    simp [neg_eq_zero.mp h0] at h1
  let q : ℝ → X := fun t ↦ ‖p t‖⁻¹ • p t
  have hpc : Continuous p :=
    continuous_id.neg.smul continuous_const |>.add
      ((continuous_const.sub continuous_id.abs).smul continuous_const)
  have hqc : Continuous q := (hpc.norm.inv₀ (fun t ↦ norm_ne_zero_iff.mpr (hp t))).smul hpc
  have hl : q (-1) = u := by simp [q, p, hu]
  have hr : q 1 = -u := by simp [q, p, hu]
  have hd : Continuous (fun t : ℝ ↦ ‖u - q t‖) := (continuous_const.sub hqc).norm
  have hi : (1 : ℝ) ∈ Set.Icc ‖u - q (-1)‖ ‖u - q 1‖ := by
    rw [hl, hr, sub_self, norm_zero, sub_neg_eq_add, norm_double hu]
    exact ⟨zero_le_one, by norm_num⟩
  obtain ⟨t, ht, hdist⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hd.continuousOn hi
  change ‖u - q t‖ = 1 at hdist
  have hlt : |t| < 1 := by
    rw [abs_lt]
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · intro he
      simp [← he, hl] at hdist
    · intro he
      rw [he, hr, sub_neg_eq_add, norm_double hu] at hdist
      norm_num at hdist
  refine ⟨‖p t‖⁻¹ * (-t), ‖p t‖⁻¹ * (1 - |t|),
    mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hp t))) (sub_pos.mpr hlt), ?_⟩
  rw [mul_smul, mul_smul, ← smul_add]
  exact ⟨norm_radial (hp t), hdist⟩

/-- A unit equilateral triangle in a two-dimensional subspace. -/
theorem unit_triangle (hX : 2 ≤ Module.finrank ℝ X) :
    ∃ u v : X, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖u - v‖ = 1 := by
  have : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := norm_radial hx
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  obtain ⟨w, hw⟩ := exists_linearIndependent_pair_of_one_lt_finrank hX hne
  obtain ⟨a, b, _, hv, huv⟩ := triangle_in_half_plane hu hw
  exact ⟨u, a • u + b • w, hu, hv, huv⟩

private theorem sum_bound {u v : X} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ‖u - v‖ = 1) : 1 ≤ ‖u + v‖ ∧ ‖u + v‖ ≤ 2 := by
  have h := norm_add_le (u + v) (u - v)
  rw [show (u + v) + (u - v) = u + u by abel, norm_double hu, huv] at h
  constructor <;> linarith [norm_add_le u v]

end Geometry

section Substitution

variable {X : Type*} [AddCommGroup X]

/-- Three possible values before the two-flow is added. -/
def ThreeValues (A B x : X) : Prop := x = A ∨ x = B ∨ x = A + B

/-- The ten values of Ω in Lemma 2.5. -/
def InOmega (A B C x : X) : Prop :=
  x = C ∨ ∃ t, ThreeValues A B t ∧ (x = t ∨ x = t + C ∨ x = t - C)

private theorem pair_values (A B : X) {p q : ℤ} (h : IsSixthRootPair p q) :
    ThreeValues A B (p • A - q • B) ∨ ThreeValues A B (-(p • A - q • B)) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [ThreeValues, sub_eq_add_neg, add_comm]

private theorem add_third {A B C t : X} (ht : ThreeValues A B t)
    {d : ℤ} (hd : |d| < 2) : InOmega A B C (t + d • C) := by
  refine Or.inr ⟨t, ht, ?_⟩
  rw [abs_lt] at hd
  rcases (show d = 0 ∨ d = 1 ∨ d = -1 by omega) with rfl | rfl | rfl <;>
    simp [sub_eq_add_neg]

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Lemma 2.5, the vector substitution of Li, Li, Luo and Su, with signs
for the reference orientation. -/
theorem omega_flow (G : LoopMultigraph V E) (hG : G.IsBridgeless) (A B C : X) :
    ∃ f : E → X, IsFlow G f ∧ ∀ e, InOmega A B C (f e) ∨ InOmega A B C (-(f e)) := by
  classical
  obtain ⟨F, hF, hnz⟩ := exists_pairFlow_of_isBridgeless G hG
  obtain ⟨d, hd, hdcast, hdlt⟩ := tutte_lift_zmod 2 _
    (hF.map (AddMonoidHom.fst (ZMod 2) (ZMod 3)))
  obtain ⟨φ, hφ, hφcast, hφlt⟩ := tutte_lift_zmod 3 _
    (hF.map (AddMonoidHom.snd (ZMod 2) (ZMod 3)))
  obtain ⟨p, q, hp, hq, -, hzero, hpair⟩ :=
    exists_sixthRoot_pair φ hφ (fun e ↦ by exact_mod_cast hφlt e)
  refine ⟨fun e ↦ p e • A - q e • B + d e • C,
    ((hp.map (zmultiplesHom X A)).sub (hq.map (zmultiplesHom X B))).add
      (hd.map (zmultiplesHom X C)), fun e ↦ ?_⟩
  have hd' : |d e| < 2 := by exact_mod_cast hdlt e
  by_cases he : φ e = 0
  · have hne : d e ≠ 0 := by
      intro h
      apply hnz e
      apply Prod.ext
      · change (F e).1 = 0
        simpa [h] using (hdcast e).symm
      · change (F e).2 = 0
        simpa [he] using (hφcast e).symm
    obtain ⟨hp0, hq0⟩ := hzero e he
    rw [abs_lt] at hd'
    rcases (show d e = 1 ∨ d e = -1 by omega) with hd1 | hd1
    · exact Or.inl (Or.inl (by simp [hp0, hq0, hd1]))
    · exact Or.inr (Or.inl (by simp [hp0, hq0, hd1]))
  · rcases pair_values A B (hpair e he) with h | h
    · exact Or.inl (add_third h hd')
    · right
      rw [neg_add, ← neg_smul]
      exact add_third h (by rwa [abs_neg])

end Substitution

section Bounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every member of Ω(−u−v, v, u−v) lies in the prescribed annulus. -/
theorem omega_bound {u v x : X} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ‖u - v‖ = 1)
    (hx : InOmega (-u - v) v (u - v) x) : 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 := by
  have hvu : ‖v - u‖ = 1 := (norm_sub_rev v u).trans huv
  have h1 := sum_bound hu hv huv
  have h2 := sum_bound hu huv (by rwa [sub_sub_cancel])
  have h3 := sum_bound hv hvu (by rwa [sub_sub_cancel])
  rcases hx with rfl | ⟨t, ht, rfl | rfl | rfl⟩
  · rw [huv]; norm_num
  · rcases ht with h | h | h <;> rw [h]
    · rwa [show -u - v = -(u + v) by abel, norm_neg]
    · rw [hv]; norm_num
    · rw [sub_add_cancel, norm_neg, hu]; norm_num
  · rcases ht with h | h | h <;> rw [h]
    · rw [show -u - v + (u - v) = -(v + v) by abel, norm_neg, norm_double hv]
      norm_num
    · rw [show v + (u - v) = u by abel, hu]; norm_num
    · rw [show -u - v + v + (u - v) = -v by abel, norm_neg, hv]; norm_num
  · rcases ht with h | h | h <;> rw [h]
    · rw [show -u - v - (u - v) = -(u + u) by abel, norm_neg, norm_double hu]
      norm_num
    · rwa [show v - (u - v) = v + (v - u) by abel]
    · rwa [show -u - v + v - (u - v) = -(u + (u - v)) by abel, norm_neg]

end Bounds

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Theorem 2.1. For every norm in dimension at least two a bridgeless graph
admits a flow with all norms in [1, 2]. -/
theorem theorem_2_1 (G : LoopMultigraph V E) (hG : G.IsBridgeless)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : 2 ≤ Module.finrank ℝ X) :
    ∃ f : E → X, IsFlow G f ∧ ∀ e, 1 ≤ ‖f e‖ ∧ ‖f e‖ ≤ 2 := by
  obtain ⟨u, v, hu, hv, huv⟩ := unit_triangle hX
  obtain ⟨f, hf, hval⟩ := omega_flow G hG (-u - v) v (u - v)
  refine ⟨f, hf, fun e ↦ ?_⟩
  rcases hval e with h | h
  · exact omega_bound hu hv huv h
  · simpa only [norm_neg] using omega_bound hu hv huv h

/-- Proposition 3.1. Substitute the sides of a unit equilateral triangle
into the three classes of Thomassen's decomposition. -/
theorem proposition_3_1 (G : LoopMultigraph V E) (hG : HasIntegerFlow G 3)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : 2 ≤ Module.finrank ℝ X) :
    HasUnitFlow G X := by
  classical
  obtain ⟨u, v, hu, hv, huv⟩ := unit_triangle hX
  obtain ⟨φ, hφ, hval⟩ := hG
  obtain ⟨p, q, hp, hq, -, -, hpair⟩ :=
    exists_sixthRoot_pair φ hφ (fun e ↦ by exact_mod_cast (hval e).2)
  refine ⟨fun e ↦ p e • u - q e • (-v),
    (hp.map (zmultiplesHom X u)).sub (hq.map (zmultiplesHom X (-v))), fun e ↦ ?_⟩
  have hunit (x : X) (h : ThreeValues u (-v) x) : ‖x‖ = 1 := by
    rcases h with rfl | rfl | rfl
    · exact hu
    · rwa [norm_neg]
    · rwa [← sub_eq_add_neg]
  rcases pair_values u (-v) (hpair e (abs_pos.mp (hval e).1)) with h | h
  · exact hunit _ h
  · simpa only [norm_neg] using hunit _ h

end GraphPuzzles.VectorFlows
