module

public import GraphPuzzles.UnitFlows.Subdivision

@[expose] public section

/-!
# Local labels on fine simplices

On the compact convex hull of each simplex, choose a Lebesgue number for
the neighbourhoods with admissible labels. A single depth of subdivision
then suffices for every cochain vanishing on these labelled simplices.
-/

namespace GraphPuzzles.UnitFlows

open Filter Metric Topology

theorem eventually_good {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Type} [DecidableEq A] (D : CochainData A) (L : X → A)
    (loc : ∀ x, ∃ s, D.good s ∧ ∀ᶠ y in 𝓝 x, L y ∈ s) (l : List X) :
    ∀ᶠ k in atTop, ∀ f : Co X, (∀ r : List X, r.length = l.length →
      (∀ x ∈ r, x ∈ convexHull ℝ {y | y ∈ l}) → D.good (r.map L).toFinset → f r = 0) →
      sdN k f l = 0 := by
  choose s hg hs using loc
  let S := convexHull ℝ {y | y ∈ l}
  have hcomp : IsCompact S := l.finite_toSet.isCompact_convexHull ℝ
  have hl : ∀ x ∈ l, x ∈ S := fun _ hx => subset_convexHull ℝ _ hx
  obtain ⟨ε, hε, hball⟩ := uniformity_basis_dist.lebesgue_number_lemma_nhds
    (U := fun x => {y | L y ∈ s x}) hcomp (fun x _ => hs x)
  obtain ⟨k₀, h⟩ := sdN_fine (X := X) l.length (diam_nonneg (s := S)) hε
  filter_upwards [eventually_ge_atTop k₀] with k hk
  intro f hf
  apply h k hk (convex_convexHull ℝ _) f l le_rfl hl
  · exact fun x hx y hy => dist_le_diam_of_mem hcomp.isBounded (hl x hx) (hl y hy)
  intro r hr hrS hdiam
  apply hf r hr hrS
  cases r with
  | nil => exact D.sub (by simp) (hg 0)
  | cons x r =>
    obtain ⟨z, hz⟩ := hball x (hrS x (List.mem_cons_self ..))
    apply D.sub _ (hg z)
    intro a ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact hz (by simpa [SetRel.ball, dist_comm] using hdiam x (List.mem_cons_self ..) y hy)

end GraphPuzzles.UnitFlows
