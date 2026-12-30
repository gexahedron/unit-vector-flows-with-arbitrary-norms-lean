module

public import GraphPuzzles.VectorFlows.CircularDrawing

@[expose] public section

/-!
# The circular flow number in Corollary 3.6

On reducing the outward values modulo r, a cubic vertex has sum r or 2r.
At either end of ab we use the sign of ab from a to b, reversing all
three signs at b. The two triples then have the same type. This bounds
the difference of the representatives on ax and xb by r − 3. Repeating
this with cd and using the cut of {e,x,y} gives the lower bound.
-/

namespace GraphPuzzles.VectorFlows

open SixFlow

/-- A negative value reverses the reference direction of the edge. -/
def HasCircularFlow {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : LoopMultigraph V E) (r : ℝ) : Prop :=
  2 ≤ r ∧ ∃ f : E → ℝ, IsFlow G f ∧ ∀ e, 1 ≤ |f e| ∧ |f e| ≤ r - 1

namespace Circular

/-- Twice the flow drawn in the figure. -/
private def values : Fin 17 → ℤ :=
  ![2,2,4,3,5, 2,2,4,3,5, 3,2,4, 3,2,4, 2]

set_option maxHeartbeats 1000000 in
private theorem upper : HasCircularFlow counterGraph (7/2) := by
  have h : IsFlow counterGraph values := by
    unfold IsFlow
    decide +kernel
  have hb : ∀ i, 2 ≤ values i ∧ values i ≤ 5 := by decide +kernel
  let half : ℤ →+ ℝ := {
    toFun := fun n => n / (2 : ℝ)
    map_zero' := by simp
    map_add' := by intros; simp [add_div] }
  refine ⟨by norm_num, _, h.map half, fun i => ?_⟩
  have h₁ : (2 : ℝ) ≤ values i := by exact_mod_cast (hb i).1
  have h₂ : (values i : ℝ) ≤ 5 := by exact_mod_cast (hb i).2
  change 1 ≤ |(values i : ℝ) / 2| ∧ |(values i : ℝ) / 2| ≤ 7/2 - 1
  rw [abs_of_pos (by linarith : 0 < (values i : ℝ) / 2)]
  constructor <;> linarith

private noncomputable def rep (r x : ℝ) : ℝ := if 0 ≤ x then x else x + r

private theorem rep_add (r x : ℝ) : ∃ n : ℤ, rep r x = x + n * r := by
  unfold rep
  split_ifs
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

private theorem rep_bounds {r x : ℝ} (h : 1 ≤ |x| ∧ |x| ≤ r - 1) :
    1 ≤ rep r x ∧ rep r x ≤ r - 1 := by
  unfold rep
  split_ifs with hp
  · rwa [abs_of_nonneg hp] at h
  · rw [abs_of_neg (not_le.mp hp)] at h
    constructor <;> linarith

private theorem near_multiple {r x : ℝ} (h : 1 ≤ |x| ∧ |x| ≤ r - 1)
    (n : ℤ) : 1 ≤ |x + n * r| := by
  have hr : 0 ≤ r := by linarith
  have hx := abs_le.mp h.2
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have hmul := mul_le_mul_of_nonneg_right hn' hr
    linarith [neg_le_abs (x + n * r)]
  · simpa using h.1
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hmul := mul_le_mul_of_nonneg_right hn' hr
    linarith [le_abs_self (x + n * r)]

/-- The representatives around a cubic vertex sum to r or 2r. -/
private theorem cubic {r x y z : ℝ} (hx : 1 ≤ |x| ∧ |x| ≤ r - 1)
    (hy : 1 ≤ |y| ∧ |y| ≤ r - 1) (hz : 1 ≤ |z| ∧ |z| ≤ r - 1) (he : x+y = z) :
    rep r x + rep r y ≤ r - 1 ∨ r + 1 ≤ rep r x + rep r y := by
  have hneg : 1 ≤ |-z| ∧ |-z| ≤ r - 1 := by rwa [abs_neg]
  have hx' := rep_bounds hx
  have hy' := rep_bounds hy
  have hz' := rep_bounds hneg
  have hsum : rep r x + rep r y + rep r (-z) = r ∨
      rep r x + rep r y + rep r (-z) = 2*r := by
    unfold rep at hx' hy' hz' ⊢
    split_ifs at * <;> first | left; linarith | right; linarith
  rcases hsum with h | h
  · left; linarith
  · right; linarith

private theorem diff {r t x y u v : ℝ} (hr : r < 7/2)
    (ht : 1 ≤ |t| ∧ |t| ≤ r - 1) (hx : 1 ≤ |x| ∧ |x| ≤ r - 1)
    (hy : 1 ≤ |y| ∧ |y| ≤ r - 1) (hu : 1 ≤ |u| ∧ |u| ≤ r - 1)
    (hv : 1 ≤ |v| ∧ |v| ≤ r - 1) (ha : t+x = u) (hb : t+y = v) :
    |rep r x - rep r y| ≤ r - 3 := by
  have ht' := rep_bounds ht
  have hx' := rep_bounds hx
  have hy' := rep_bounds hy
  rcases cubic ht hx hu ha with h | h <;> rcases cubic ht hy hv hb with k | k <;>
    rw [abs_le] <;> constructor <;> linarith

private theorem cut {f : Fin 17 → ℝ} (hf : IsFlow counterGraph f) (S : Finset (Fin 10))
    (O I : Finset (Fin 17))
    (ho : Finset.univ.filter (fun i => counterGraph.endAt i 0 ∈ S ∧
        counterGraph.endAt i 1 ∉ S) = O)
    (hi : Finset.univ.filter (fun i => counterGraph.endAt i 0 ∉ S ∧
        counterGraph.endAt i 1 ∈ S) = I) :
    ∑ i ∈ O, f i = ∑ i ∈ I, f i := by
  have h := sum_div_eq_cross (G := counterGraph) f S
  rw [← Finset.sum_filter, ← Finset.sum_filter, ho, hi] at h
  exact sub_eq_zero.mp (h.symm.trans (Finset.sum_eq_zero fun i _ => hf i))

set_option maxHeartbeats 1000000 in
private theorem lower {r : ℝ} (hf : HasCircularFlow counterGraph r) : 7/2 ≤ r := by
  by_contra! hr
  obtain ⟨_,f,hf,hb⟩ := hf
  have ha := cut hf {0} {0,1} {2} (by decide +kernel) (by decide +kernel)
  have hb' := cut hf {1} {4} {0,3} (by decide +kernel) (by decide +kernel)
  have hc := cut hf {2} {5,6} {7} (by decide +kernel) (by decide +kernel)
  have hd := cut hf {3} {9} {5,8} (by decide +kernel) (by decide +kernel)
  have he := cut hf {4,6,7} {3,8} {1,6,16} (by decide +kernel) (by decide +kernel)
  simp at ha hb' hc hd he
  have h₁ := diff hr (hb 0) (hb 1) (hb 3) (hb 2) (hb 4) ha hb'.symm
  have h₂ := diff hr (hb 5) (hb 6) (hb 8) (hb 7) (hb 9) hc hd.symm
  obtain ⟨a,ha⟩ := rep_add r (f 1)
  obtain ⟨b,hb'⟩ := rep_add r (f 3)
  obtain ⟨c,hc⟩ := rep_add r (f 6)
  obtain ⟨d,hd⟩ := rep_add r (f 8)
  have heq : f 16 + ((b-a+d-c : ℤ) : ℝ) * r =
      (rep r (f 3) - rep r (f 1)) + (rep r (f 8) - rep r (f 6)) := by
    rw [ha,hb',hc,hd,Int.cast_sub,Int.cast_add,Int.cast_sub]
    linarith
  have h := near_multiple (hb 16) (b-a+d-c)
  rw [heq] at h
  have ht := abs_add_le (rep r (f 3) - rep r (f 1)) (rep r (f 8) - rep r (f 6))
  rw [abs_sub_comm (rep r (f 3)), abs_sub_comm (rep r (f 8))] at ht
  linarith

end Circular

theorem counter_circular : IsLeast {r | HasCircularFlow counterGraph r} (7/2) :=
  ⟨Circular.upper, fun _ hr => Circular.lower hr⟩

theorem counter_no_three : ¬ HasIntegerFlow counterGraph 3 := by
  rintro ⟨f,hf,hb⟩
  have h : HasCircularFlow counterGraph 3 := by
    refine ⟨by norm_num, _, hf.map (Int.castAddHom ℝ), fun e => ?_⟩
    change 1 ≤ |(f e : ℝ)| ∧ |(f e : ℝ)| ≤ 3 - 1
    have h := hb e
    change 0 < |f e| ∧ |f e| < (3 : ℤ) at h
    rw [show (3 : ℝ) - 1 = 2 by norm_num]
    exact_mod_cast (show (1 : ℤ) ≤ |f e| ∧ |f e| ≤ 2 by omega)
  have := Circular.lower h
  norm_num at this

end GraphPuzzles.VectorFlows
