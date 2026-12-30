module

public import GraphPuzzles.UnitFlows.Chains
public import GraphPuzzles.UnitFlows.Cochain
public import GraphPuzzles.UnitFlows.Subdivision

@[expose] public section

/-!
# The cyclic obstruction on a subdivided square

Pull the label cochains back to the source and subdivide. We only need
equivariance on the cones through dimension eleven. The last cone can be
any filling on which sufficiently small simplices have admissible labels.
-/

namespace GraphPuzzles.UnitFlows

open Filter

variable {X A : Type}

private theorem map_power (T : X → X) (i : ℕ) (l : List X) :
    (List.map T)^[i] l = l.map (T^[i]) := by
  induction i with
  | zero => exact (List.map_id _).symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, List.map_map, Function.iterate_succ']

private theorem act_pull (T : X → X) (R : A → A) (L : X → A) (n : ℕ)
    (f : Co A) (r : List X) (h : ∀ x ∈ r, ∀ i : ℕ, L (T^[i] x) = R^[i] (L x)) :
    Chains.act T n (fun t => f (t.map L)) r = Chains.act R n f (r.map L) := by
  have e (i : ℕ) : f (((List.map T)^[i] r).map L) = f ((List.map R)^[i] (r.map L)) := by
    rw [map_power, map_power, List.map_map, List.map_map]
    exact congrArg f (List.map_congr_left fun x hx => h x hx i)
  unfold Chains.act
  split
  · exact congrArg₂ (· - ·) (e 1) (e 0)
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (e 0) (e 1)) (e 2)) (e 3)) (e 4)

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem sdN_act (T : X →ₗ[ℝ] X) (k n : ℕ) (f : Co X) (l : List X) :
    sdN k (Chains.act T n f) l = Chains.act T n (sdN k f) l := by
  unfold Chains.act
  by_cases he : n % 2 = 1
  · simp only [ite_eq_left he, sdN_sub, sdN_map]
  simp only [ite_eq_right he, sdN_add, sdN_map]

/-- A sufficiently fine labelling with an equivariant boundary has zero
signed count on each directed edge between two fixed labels of the target. -/
theorem obstruction_sd [DecidableEq A]
    (D : CochainData A) (T : X →ₗ[ℝ] X) (hT : ∀ x, T (T (T (T (T x)))) = x)
    {a b c d : X} (ha : T a = a) (hb : T b = b) (hc : T c = c) (hd : T d = d)
    (p : ℕ → X) {u v : A} (hu : D.rot u = u) (hv : D.rot v = v) (L : X → A)
    (hrot : ∀ n, 1 ≤ n → n ≤ 10 → ∀ l, Chains.Support T p a b c d n l →
      ∀ x ∈ convexHull ℝ {y | y ∈ p n :: l}, ∀ i : ℕ, L (T^[i] x) = D.rot^[i] (L x))
    (hgood : ∀ n, 1 ≤ n → n ≤ 11 → ∀ l, Chains.Support T p a b c d n l →
      ∀ᶠ k in atTop, ∀ f : Co X, (∀ r : List X, r.length = n+2 →
        (∀ x ∈ r, x ∈ convexHull ℝ {y | y ∈ p n :: l}) →
        D.good (r.map L).toFinset → f r = 0) → sdN k f (p n :: l) = 0) :
    ∀ᶠ k in atTop,
      sdN k (fun r => edgeCo u v (r.map L)) [a,b] +
      sdN k (fun r => edgeCo u v (r.map L)) [b,c] +
      sdN k (fun r => edgeCo u v (r.map L)) [c,d] +
      sdN k (fun r => edgeCo u v (r.map L)) [d,a] = 0 := by
  have hall : ∀ᶠ k in atTop, ∀ n ∈ Set.Icc 1 11,
      ∀ l ∈ {l | Chains.Support T p a b c d n l}, ∀ f : Co X,
      (∀ r : List X, r.length = n+2 →
        (∀ x ∈ r, x ∈ convexHull ℝ {y | y ∈ p n :: l}) →
        D.good (r.map L).toFinset → f r = 0) → sdN k f (p n :: l) = 0 := by
    apply (Set.finite_Icc _ _).eventually_all.mpr
    intro n hn
    apply (Chains.Support.finite T p a b c d n).eventually_all.mpr
    exact hgood n hn.1 hn.2
  filter_upwards [hall] with k hk
  let g : ℕ → Co X := fun n r => D.ladder (edgeCo u v) n (r.map L)
  have he : g 1 = fun r => edgeCo u v (r.map L) := by simp only [g, D.ladder_one]
  rw [← he]
  apply Chains.obstruction (p := p) hT ha hb hc hd (fun n => sdN k (g n))
  · intro n hn hm l hl
    rw [← sdN_cob, ← sdN_act, ← sub_eq_zero, ← sdN_sub]
    apply hk n ⟨hn, by omega⟩ l hl
    intro r hr hs hg
    apply sub_eq_zero.mpr
    unfold g
    rw [← cob_map, act_pull T D.rot L _ _ _ (fun x hx => hrot n hn hm l hl x (hs x hx))]
    exact D.ladder_step (edgeCo_alt u v) (D.edgeCo_rot hu hv) hn
      ((List.length_map ..).trans hr) hg
  · intro l hl
    rw [← sdN_cob]
    apply hk 11 ⟨by decide, le_rfl⟩ l hl
    intro r hr _ hg
    unfold g
    rw [← cob_map]
    exact D.ladder_top (edgeCo_alt u v) ((List.length_map ..).trans hr) hg

end GraphPuzzles.UnitFlows
