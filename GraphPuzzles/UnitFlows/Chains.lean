module

public import GraphPuzzles.UnitFlows.Cob
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Cones over a fixed square

Starting with a square fixed pointwise by a cyclic action, cone off each
cycle and take either a difference of two translates or the sum of all five.
Consecutive operators annihilate each other, so this construction gives
another cycle. We evaluate chains on cochains directly. The support keeps
track of which simplices occur before cancellation.
-/

namespace GraphPuzzles.UnitFlows.Chains

variable {X : Type} {T : X → X} {p : ℕ → X} {a b c d : X}

/-- The lists of vertices occurring in each cycle. -/
inductive Support (T : X → X) (p : ℕ → X) (a b c d : X) : ℕ → List X → Prop
  | base {l} (h : l = [a,b] ∨ l = [b,c] ∨ l = [c,d] ∨ l = [d,a]) : Support T p a b c d 1 l
  | step {n l} (h : Support T p a b c d n l) (i : ℕ)
      (hi : i < (if n % 2 = 1 then 2 else 5)) :
      Support T p a b c d (n+1) (((List.map T)^[i]) (p n :: l))

theorem Support.length {n l} (h : Support T p a b c d n l) : l.length = n + 1 := by
  induction h with
  | base e => rcases e with rfl | rfl | rfl | rfl <;> rfl
  | step h i hi ih =>
    have hmap (l : List X) (k : ℕ) : ((List.map T)^[k] l).length = l.length := by
      induction k with
      | zero => rfl
      | succ k hk => rw [Function.iterate_succ_apply', List.length_map, hk]
    rw [hmap, List.length_cons, ih]

theorem Support.finite (T : X → X) (p : ℕ → X) (a b c d : X) (n : ℕ) :
    Set.Finite {l | Support T p a b c d n l} := by
  induction n with
  | zero =>
    apply Set.finite_empty.subset
    intro l h
    cases h
  | succ n ih =>
    have hbase : Set.Finite ({[a,b], [b,c], [c,d], [d,a]} : Set (List X)) := by simp
    have hstep := (ih.prod (Set.finite_univ (α := Fin 5))).image
      (fun q : List X × Fin 5 => ((List.map T)^[q.2.val]) (p n :: q.1))
    refine (hbase.union hstep).subset ?_
    intro l h
    cases h with
    | base e => exact Or.inl (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using e)
    | step he i hi =>
      have hi' : i < 5 := by split at hi <;> omega
      exact Or.inr ⟨(_, ⟨i, hi'⟩), ⟨he, Set.mem_univ _⟩, rfl⟩

/-- The two alternating operators on cochains. -/
def act (T : X → X) (n : ℕ) (f : Co X) : Co X := fun l =>
  if n % 2 = 1 then f (l.map T) - f l
  else f l + f (l.map T) + f ((l.map T).map T) +
    f (((l.map T).map T).map T) + f ((((l.map T).map T).map T).map T)

private theorem act_congr {n : ℕ} {f g : Co X} {l : List X}
    (e : ∀ i : ℕ, i < (if n % 2 = 1 then 2 else 5) →
      f ((List.map T)^[i] l) = g ((List.map T)^[i] l)) :
    act T n f l = act T n g l := by
  unfold act
  split <;> rename_i hn
  · rw [ite_eq_left hn] at e
    exact congrArg₂ (· - ·) (e 1 (by omega)) (e 0 (by omega))
  · rw [ite_eq_right hn] at e
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (e 0 (by omega)) (e 1 (by omega))) (e 2 (by omega)))
      (e 3 (by omega))) (e 4 (by omega))

private theorem act_pair (hT : ∀ x, T (T (T (T (T x)))) = x)
    (n : ℕ) (f : Co X) (l : List X) : act T n (act T (n+1) f) l = 0 := by
  have h : ((((l.map T).map T).map T).map T).map T = l := by
    simp only [List.map_map, Function.comp_def, hT]
    exact List.map_id _
  by_cases he : n % 2 = 1
  · have ho : ¬(n+1) % 2 = 1 := by omega
    simp only [act, ite_eq_left he, ite_eq_right ho, h]
    abel
  · have ho : (n+1) % 2 = 1 := by omega
    simp only [act, ite_eq_right he, ite_eq_left ho, h]
    abel

private theorem act_cob (T : X → X) (n : ℕ) (f : Co X) :
    act T n (cob f) = cob (act T n f) := by
  funext l
  unfold act
  by_cases he : n % 2 = 1
  · simp only [ite_eq_left he, cob_minus, ← cob_map]
  · simp only [ite_eq_right he, cob_add, cob_map]

/-- The cycle in dimension n+1, viewed as an evaluation on cochains. -/
private def cycle (T : X → X) (p : ℕ → X) (a b c d : X) : ℕ → Co X → K
  | 0, f => f [a,b] + f [b,c] + f [c,d] + f [d,a]
  | n+1, f => cycle T p a b c d n (fun l => act T (n+1) f (p (n+1) :: l))

private theorem cycle_congr (n : ℕ) {f g : Co X}
    (e : ∀ l, Support T p a b c d (n+1) l → f l = g l) :
    cycle T p a b c d n f = cycle T p a b c d n g := by
  induction n generalizing f g with
  | zero =>
    rw [cycle, cycle, e _ (.base (.inl rfl)), e _ (.base (.inr (.inl rfl))),
      e _ (.base (.inr (.inr (.inl rfl)))), e _ (.base (.inr (.inr (.inr rfl))))]
  | succ n ih =>
    rw [cycle, cycle]
    exact ih (fun l hl => act_congr (fun i hi => e _ (.step hl i hi)))

private theorem cycle_zero (T : X → X) (p : ℕ → X) (a b c d : X) (n : ℕ) :
    cycle T p a b c d n (fun _ => 0) = 0 := by
  induction n with
  | zero => simp [cycle]
  | succ n ih =>
    rw [cycle]
    refine Eq.trans ?_ ih
    apply congrArg (cycle T p a b c d n)
    funext l
    unfold act
    split <;> simp

private theorem cycle_sub (T : X → X) (p : ℕ → X) (a b c d : X) (n : ℕ) (f g : Co X) :
    cycle T p a b c d n (fun l => f l - g l) =
      cycle T p a b c d n f - cycle T p a b c d n g := by
  induction n generalizing f g with
  | zero => simp only [cycle]; abel
  | succ n ih =>
    simp only [cycle]
    rw [← ih]
    apply congrArg (cycle T p a b c d n)
    funext l
    unfold act
    by_cases h : (n+1) % 2 = 1
    · simp only [ite_eq_left h]
      exact sub_sub_sub_comm _ _ _ _
    · simp only [ite_eq_right h, ← add_sub_add_comm]

section

variable (hT : ∀ x, T (T (T (T (T x)))) = x) (ha : T a = a)
  (hb : T b = b) (hc : T c = c) (hd : T d = d)
include hT ha hb hc hd

private theorem cycle_act (p : ℕ → X) (n : ℕ) (f : Co X) :
    cycle T p a b c d n (act T (n+1) f) = 0 := by
  cases n with
  | zero => simp [cycle, act, ha, hb, hc, hd]
  | succ n =>
    rw [cycle]
    simp only [act_pair hT, cycle_zero]

private theorem cycle_cob (p : ℕ → X) (n : ℕ) (f : Co X) :
    cycle T p a b c d n (cob f) = 0 := by
  induction n generalizing f with
  | zero => simp only [cycle, cob]; abel
  | succ n ih =>
    rw [cycle, act_cob]
    simp only [cob, cycle_sub, cycle_act hT ha hb hc hd, ih, sub_zero]

private theorem cycle_cone (p : ℕ → X) (n : ℕ) (f : Co X) :
    cycle T p a b c d n (fun l => cob f (p (n+1) :: l)) = cycle T p a b c d n f := by
  simp only [cob, cycle_sub, cycle_cob hT ha hb hc hd, sub_zero]

/-- A tower of cochains satisfying the indicated coboundary relations on the
cones has zero initial evaluation around the square. -/
theorem obstruction (f : ℕ → Co X)
    (hs : ∀ n, 1 ≤ n → n ≤ 10 → ∀ l, Support T p a b c d n l →
      cob (f n) (p n :: l) = act T n (f (n+1)) (p n :: l))
    (ht : ∀ l, Support T p a b c d 11 l → cob (f 11) (p 11 :: l) = 0) :
    f 1 [a,b] + f 1 [b,c] + f 1 [c,d] + f 1 [d,a] = 0 := by
  have eval (n : ℕ) (hn : n ≤ 10) : cycle T p a b c d n (f (n+1)) =
      cycle T p a b c d 0 (f 1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih (by omega), cycle, ← cycle_cone hT ha hb hc hd p n (f (n+1))]
      exact cycle_congr n (fun l hl => (hs (n+1) (by omega) hn l hl).symm)
  change cycle T p a b c d 0 (f 1) = 0
  rw [← eval 10 le_rfl, ← cycle_cone hT ha hb hc hd p, ← cycle_zero T p a b c d 10]
  exact cycle_congr 10 ht

end

end GraphPuzzles.UnitFlows.Chains
