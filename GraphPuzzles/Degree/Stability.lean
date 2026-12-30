module

public import GraphPuzzles.Degree.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

/-!
# Stability and homotopy invariance

The norm has a positive lower bound on the boundary of an admissible
domain. Uniform continuity of a homotopy on the compact cylinder makes
nearby slices uniformly close. Consequently any locally constant
integer invariant of admissible maps stays constant along this homotopy.
-/

namespace BrouwerDegree

variable {n : ℕ} {U : Set (Space n)} {f g : Space n → Space n}

/-- The boundary values stay uniformly away from zero, including the
vacuous case of empty boundary. -/
theorem Admissible.gap (h : Admissible U f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ frontier U, δ ≤ ‖f x‖ := by
  have hc : IsCompact (frontier U) :=
    h.compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  exact hc.exists_forall_le' (h.cont.norm.mono frontier_subset_closure)
    (fun x hx => norm_pos_iff.mpr (h.free x hx))

/-- Uniform perturbations smaller than the boundary gap preserve admissibility. -/
theorem Admissible.of_near (h : Admissible U f) {δ : ℝ}
    (hb : ∀ x ∈ frontier U, δ ≤ ‖f x‖) (hc : ContinuousOn g (closure U))
    (hne : Near U f g δ) : Admissible U g := by
  refine ⟨h.isOpen, h.compact, hc, ?_⟩
  intro x hx hz
  have hi := hne x (frontier_subset_closure hx)
  rw [hz, dist_zero_right] at hi
  exact (hb x hx).not_gt hi

/-- Uniform closeness of the slices near any specified time. -/
theorem near_slices (H : ℝ → Space n → Space n)
    (hc : ContinuousOn (Function.uncurry H) (Set.Icc (0 : ℝ) 1 ×ˢ closure U))
    (hU : IsCompact (closure U)) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist s t < δ → Near U (H s) (H t) ε := by
  have huc := (isCompact_Icc.prod hU).uniformContinuousOn_of_continuous hc
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε he
  refine ⟨δ, hd, ?_⟩
  intro s hs t ht hst x hx
  apply hδ (s, x) ⟨hs, hx⟩ (t, x) ⟨ht, hx⟩
  rw [Prod.dist_eq, dist_self]
  exact max_lt hst hd

/-- Homotopy invariance for an integer-valued function locally constant in
the uniform metric on the admissible maps. -/
theorem homotopy_invariant (D : (Space n → Space n) → ℤ)
    (hD : ∀ f, Admissible U f → ∃ ε : ℝ, 0 < ε ∧
      ∀ g, Admissible U g → Near U f g ε → D f = D g)
    (H : ℝ → Space n → Space n)
    (hc : ContinuousOn (Function.uncurry H) (Set.Icc (0 : ℝ) 1 ×ˢ closure U))
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, Admissible U (H t)) : D (H 0) = D (H 1) := by
  have h : ContinuousOn (fun t => D (H t)) (Set.Icc (0 : ℝ) 1) := by
    refine Metric.continuousOn_iff.mpr ?_
    intro t ht r hr
    obtain ⟨ε, he, hε⟩ := hD (H t) (ha t ht)
    obtain ⟨δ, hd, hδ⟩ := near_slices H hc (ha t ht).compact he
    refine ⟨δ, hd, ?_⟩
    intro s hs hst
    have eq := hε (H s) (ha s hs) (hδ t ht s hs (by rwa [dist_comm]))
    rw [eq, dist_self]
    exact hr
  exact isPreconnected_Icc.constant h (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one)

end BrouwerDegree
