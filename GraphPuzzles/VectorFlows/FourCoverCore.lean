module

public import GraphPuzzles.SixFlow.Tutte
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The oriented four-cycle double cover in Lemma 4.2

An oriented member is its integer flow of signed incidences. At each edge
the four flows have a single 1 and a single −1. The proof constructs them
by Zhang's transformation from circulations on the two even subgraphs
and their symmetric difference.
-/

namespace GraphPuzzles.VectorFlows

open SixFlow

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable {G : LoopMultigraph V E}

/-- Two of the three even subgraphs contain the edge. -/
private def Twice (a b c : ℤ) : Prop :=
  (a = 0 ∧ (b = 1 ∨ b = -1) ∧ (c = 1 ∨ c = -1)) ∨
  ((a = 1 ∨ a = -1) ∧ b = 0 ∧ (c = 1 ∨ c = -1)) ∨
  ((a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ c = 0)

/-- Three signed indicators. The two even sets are the odd supports of
`φ` and `g = (φ - a) / 2`. Their symmetric difference is the odd support
of `φ + g`. Reduction modulo two followed by lifting orients each set. -/
private theorem three_circulations (φ : E → ℤ) (hφ : IsFlow G φ)
    (hb : ∀ e, 0 < |φ e| ∧ |φ e| < 4) :
    ∃ a b c : E → ℤ, IsFlow G a ∧ IsFlow G b ∧ IsFlow G c ∧
      ∀ e, Twice (a e) (b e) (c e) := by
  classical
  have lift {f : E → ℤ} (hf : IsFlow G f) :=
    exists_parity_flow (G := G) f (fun v ↦ by rw [hf v]; exact dvd_zero 2)
  obtain ⟨a, ha, ham⟩ := lift hφ
  let g : E → ℤ := fun e ↦ (φ e - a e) / 2
  have hg2 : ∀ e, 2 * g e = φ e - a e :=
    fun e ↦ Int.mul_ediv_cancel' (Int.ModEq.dvd (ham e).1)
  have hg : IsFlow G g := by
    intro v
    have h2 : (2 : ℤ) • g = φ - a := funext fun e ↦ by simp [hg2 e]
    have := (hφ.sub ha) v
    rw [← h2, div_zsmul, smul_eq_mul] at this
    omega
  obtain ⟨b, hb', hbm⟩ := lift hg
  obtain ⟨c, hc, hcm⟩ := lift (hφ.add hg)
  refine ⟨a, b, c, ha, hb', hc, fun e ↦ ?_⟩
  have h := hb e
  have hi := ham e
  have hj := hbm e
  have hk := hcm e
  have h2 := hg2 e
  simp only [Int.ModEq, Pi.add_apply, abs_lt, lt_abs] at h hi hj hk
  unfold Twice
  omega

/-- Each edge lies in two different members with opposite orientations. -/
def OppositePair (s : Fin 4 → ℤ) : Prop :=
  ∃ i j : Fin 4, i ≠ j ∧ ∀ k, s k = (if k = i then 1 else 0) - (if k = j then 1 else 0)

/-- The twelve possibilities for the three signs in Zhang's formula. -/
private theorem zhang_entry {a b c : ℤ} (h : Twice a b c) :
    let t := (a + b + c) / 2
    2 * t = a + b + c ∧ OppositePair ![a - t, b - t, c - t, t] := by
  rcases h with ⟨rfl, rfl|rfl, rfl|rfl⟩ | ⟨rfl|rfl, rfl, rfl|rfl⟩ |
    ⟨rfl|rfl, rfl|rfl, rfl⟩
  all_goals unfold OppositePair; decide

/-- The implication (i) → (iii) of Lemma 4.2. The fourth signed
indicator is half the sum of the three circulations. -/
theorem four_cover (φ : E → ℤ) (hφ : IsFlow G φ)
    (hb : ∀ e, 0 < |φ e| ∧ |φ e| < 4) :
    ∃ σ : Fin 4 → E → ℤ, (∀ i, IsFlow G (σ i)) ∧ ∀ e, OppositePair (fun i ↦ σ i e) := by
  obtain ⟨a, b, c, ha, hb', hc, ht⟩ := three_circulations φ hφ hb
  let t (e : E) := (a e + b e + c e) / 2
  have ht' : IsFlow G t := by
    have h2 : (2 : ℤ) • t = a + b + c := by
      funext e
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, t] using (zhang_entry (ht e)).1
    intro v
    have := ((ha.add hb').add hc) v
    rw [← h2, div_zsmul, smul_eq_mul] at this
    omega
  refine ⟨![a - t, b - t, c - t, t], fun i ↦ ?_, fun e ↦ ?_⟩
  · fin_cases i
    · exact ha.sub ht'
    · exact hb'.sub ht'
    · exact hc.sub ht'
    · exact ht'
  · obtain ⟨i, j, hij, he⟩ := (zhang_entry (ht e)).2
    refine ⟨i, j, hij, fun k ↦ ?_⟩
    rw [← he]
    fin_cases k <;> rfl

/-- The point assignment of Section 4.1. Assigning `p i` to member
`i` turns every edge value into a difference of two distinct labels. -/
theorem flow_of_four_points {X : Type*} [AddCommGroup X] (p : Fin 4 → X)
    (φ : E → ℤ) (hφ : IsFlow G φ) (hb : ∀ e, 0 < |φ e| ∧ |φ e| < 4) :
    ∃ F : E → X, IsFlow G F ∧ ∀ e, ∃ i j, i ≠ j ∧ F e = p i - p j := by
  obtain ⟨σ, hσ, hs⟩ := four_cover φ hφ hb
  refine ⟨fun e ↦ ∑ i, σ i e • p i, ?_, fun e ↦ ?_⟩
  · have h (i : Fin 4) : IsFlow G (fun e ↦ σ i e • p i) :=
      (hσ i).map (zmultiplesHom X (p i))
    simp only [Fin.sum_univ_four]
    exact (((h 0).add (h 1)).add (h 2)).add (h 3)
  · obtain ⟨i, j, hij, he⟩ := hs e
    refine ⟨i, j, hij, ?_⟩
    simp [he, sub_smul, ite_smul, Finset.sum_sub_distrib]

end GraphPuzzles.VectorFlows
