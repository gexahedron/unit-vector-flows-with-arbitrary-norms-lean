module

public import GraphPuzzles.Degree.Approx
public import GraphPuzzles.Degree.Bridge

@[expose] public section

/-!
# Brouwer degree on a bounded open set

Choose one regular approximation within half the boundary gap.
Independence of the approximation implies local constancy and
homotopy invariance for maps continuous on the closed domain.
-/

noncomputable section

namespace BrouwerDegree

variable {n : ℕ} {U V : Set (Space n)} {f g : Space n → Space n} {ε δ : ℝ}

theorem Near.mono (h : Near U f g ε) (hv : V ⊆ U) (hle : ε ≤ δ) : Near V f g δ :=
  fun x hx => (h x (closure_mono hv hx)).trans_le hle

open scoped Classical in
/-- Brouwer degree at zero. The value outside the admissible case is a convention. -/
def degree (U : Set (Space n)) (f : Space n → Space n) : ℤ :=
  if h : Admissible U f then count U (h.approx (half_pos h.gap.choose_spec.1)).choose else 0

/-- Every sufficiently close regular approximation computes the same degree. -/
theorem Admissible.degree_eq_count_of_near (h : Admissible U f) (hg : Regular U g)
    (he : 0 < ε) (hb : ∀ x ∈ frontier U, 2 * ε ≤ ‖f x‖) (hne : Near U f g ε) :
    degree U f = count U g := by
  rw [degree, dite_eq_left h]
  let r := h.gap.choose / 2
  have hr : 0 < r := half_pos h.gap.choose_spec.1
  obtain ⟨hk, hnear⟩ := (h.approx hr).choose_spec
  refine counts_agree hk hg (lt_max_of_lt_right he) (f := f) ?_
    (hnear.mono Set.Subset.rfl (le_max_left r ε)) (hne.mono Set.Subset.rfl (le_max_right r ε))
  intro x hx
  have hrx : 2 * r ≤ ‖f x‖ := by
    unfold r
    linarith [h.gap.choose_spec.2 x hx]
  rcases max_choice r ε with H | H
  · rw [H]; exact hrx
  · rw [H]; exact hb x hx

theorem Admissible.radius (h : Admissible U f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ frontier U, 2 * ε ≤ ‖f x‖ := by
  obtain ⟨r, hr, hgap⟩ := h.gap
  exact ⟨r / 2, half_pos hr, fun x hx => by linarith [hgap x hx]⟩

theorem Regular.degree_eq_count (h : Regular U f) : degree U f = count U f := by
  obtain ⟨r, hr, hb⟩ := h.toAdmissible.radius
  exact h.toAdmissible.degree_eq_count_of_near h hr hb (fun _ _ => by rwa [dist_self])

/-- Local constancy in the uniform metric on the closed domain. -/
theorem Admissible.stable (h : Admissible U f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g, Admissible U g → Near U f g ε → degree U f = degree U g := by
  obtain ⟨r, hr, hb⟩ := h.radius
  refine ⟨r / 2, half_pos hr, fun g hg hnear => ?_⟩
  obtain ⟨s, hs, hc⟩ := hg.radius
  obtain ⟨k, hk, hkg⟩ := hg.approx (lt_min hs (half_pos hr))
  have hkf : Near U f k r := by
    intro x hx
    refine (dist_triangle (f x) (g x) (k x)).trans_lt ?_
    have h₁ := hnear x hx
    have h₂ := (lt_min_iff.mp (hkg x hx)).2
    linarith
  rw [h.degree_eq_count_of_near hk hr hb hkf,
    hg.degree_eq_count_of_near hk hs hc (hkg.mono Set.Subset.rfl (min_le_left _ _))]

/-- (D2) Jointly continuous homotopies avoiding zero on the boundary preserve degree. -/
theorem degree_homotopy (H : ℝ → Space n → Space n)
    (hc : ContinuousOn (Function.uncurry H) (Set.Icc (0 : ℝ) 1 ×ˢ closure U))
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, Admissible U (H t)) :
    degree U (H 0) = degree U (H 1) :=
  homotopy_invariant (degree U) (fun _ h => h.stable) H hc ha

end BrouwerDegree
