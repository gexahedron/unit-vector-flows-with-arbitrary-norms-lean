module

public import GraphPuzzles.VectorFlows.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The drawing in Corollary 3.6

We give integer coordinates in general position relative to the seventeen edge lines.
For every pair of edges, one of the two supporting lines misses the interior of
the other edge. A determinant calculation proves this in the real plane.
-/

namespace GraphPuzzles.VectorFlows

variable {V E : Type*} [Fintype V] [Fintype E]

/-- No loops or parallel edges. -/
def IsSimpleGraph (G : LoopMultigraph V E) : Prop :=
  (∀ e, G.endAt e 0 ≠ G.endAt e 1) ∧
  ∀ e f, (G.endAt e 0 = G.endAt f 0 ∧ G.endAt e 1 = G.endAt f 1) ∨
    (G.endAt e 0 = G.endAt f 1 ∧ G.endAt e 1 = G.endAt f 0) → e = f

/-- A straight-line plane drawing with distinct vertices and disjoint edge interiors. -/
def HasPlaneDrawing (G : LoopMultigraph V E) : Prop :=
  ∃ p : V → ℝ × ℝ, Function.Injective p ∧
    (∀ e v, p v ∉ openSegment ℝ (p (G.endAt e 0)) (p (G.endAt e 1))) ∧
    ∀ e f, e ≠ f → Disjoint (openSegment ℝ (p (G.endAt e 0)) (p (G.endAt e 1)))
      (openSegment ℝ (p (G.endAt f 0)) (p (G.endAt f 1)))

/-- The vertex order is a, b, c, d, e, f, x, y, z, w. We use the orientation in the figure. -/
def counterGraph : LoopMultigraph (Fin 10) (Fin 17) :=
  ⟨![![0,1], ![0,6], ![8,0], ![6,1], ![1,8],
     ![2,3], ![2,7], ![9,2], ![7,3], ![3,9],
     ![7,6], ![6,4], ![4,7], ![8,9], ![5,8], ![9,5], ![5,4]]⟩

set_option maxHeartbeats 1000000 in
theorem counter_simple : IsSimpleGraph counterGraph := by
  unfold IsSimpleGraph
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem counter_degree : ∀ v, counterGraph.degree v ≤ 4 := by
  decide +kernel

namespace Drawing

private def pos : Fin 10 → ℤ × ℤ :=
  ![(-6,1), (-2,0), (2,0), (6,-1), (0,1), (0,-1), (-4,2), (4,2), (-4,-2), (4,-2)]

private noncomputable def pt (v : Fin 10) : ℝ × ℝ := ((pos v).1, (pos v).2)

private theorem pt_inj : Function.Injective pt := by
  have h : ∀ i j, pos i = pos j → i = j := by decide +kernel
  intro i j hij
  apply h
  simp only [pt, Prod.mk.injEq, Int.cast_inj] at hij
  exact Prod.ext hij.1 hij.2

private def det {R : Type} [CommRing R] (x y z : R × R) : R :=
  (y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1)

private theorem det_pt (i j k : Fin 10) :
    det (pt i) (pt j) (pt k) = ((det (pos i) (pos j) (pos k) : ℤ) : ℝ) := by
  simp [pt, det]

private theorem det_combo (x y u v : ℝ × ℝ) (a b : ℝ) (h : a+b = 1) :
    det x y (a • u + b • v) = a * det x y u + b * det x y v := by
  rw [show b = 1 - a by linarith]
  simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem det_zero {x y z : ℝ × ℝ} (hz : z ∈ openSegment ℝ x y) : det x y z = 0 := by
  obtain ⟨a,b,_,_,hab,rfl⟩ := hz
  rw [det_combo _ _ _ _ _ _ hab]
  simp [det, mul_comm]

private def side (e : Fin 17) (v : Fin 10) : ℤ :=
  det (pos (counterGraph.endAt e 0)) (pos (counterGraph.endAt e 1)) (pos v)

private abbrev together (x y : ℤ) :=
  (0 ≤ x ∧ 0 ≤ y ∧ 0 < x+y) ∨ (x ≤ 0 ∧ y ≤ 0 ∧ x+y < 0)

private abbrev misses (e f : Fin 17) :=
  together (side e (counterGraph.endAt f 0)) (side e (counterGraph.endAt f 1))

set_option maxHeartbeats 2500000 in
private theorem no_third : ∀ e v, side e v = 0 →
    v = counterGraph.endAt e 0 ∨ v = counterGraph.endAt e 1 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
private theorem apart : ∀ e f, e ≠ f → misses e f ∨ misses f e := by
  decide +kernel

private theorem positive {x y : ℤ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < x+y) : 0 < a * x + b * y := by
  have h : 0 < x ∨ 0 < y := by omega
  rcases h with h | h <;> positivity

private theorem separate {e f : Fin 17} (h : misses e f) :
    Disjoint (openSegment ℝ (pt (counterGraph.endAt e 0)) (pt (counterGraph.endAt e 1)))
      (openSegment ℝ (pt (counterGraph.endAt f 0)) (pt (counterGraph.endAt f 1))) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz'
  have he := det_zero hz
  rw [det_combo _ _ _ _ _ _ hab, det_pt, det_pt] at he
  let x := side e (counterGraph.endAt f 0)
  let y := side e (counterGraph.endAt f 1)
  change a * (x : ℝ) + b * (y : ℝ) = 0 at he
  change together x y at h
  rcases h with ⟨hx,hy,hs⟩ | ⟨hx,hy,hs⟩
  · exact (positive ha hb hx hy hs).ne' he
  · have hn := positive ha hb (neg_nonneg.mpr hx) (neg_nonneg.mpr hy) (by omega)
    rw [Int.cast_neg, Int.cast_neg, mul_neg, mul_neg, ← neg_add, he, neg_zero] at hn
    exact (lt_irrefl _ hn)

end Drawing

open Drawing in
theorem counter_planar : HasPlaneDrawing counterGraph := by
  refine ⟨pt, pt_inj, ?_, ?_⟩
  · intro e v h
    have hz := det_zero h
    rw [det_pt, Int.cast_eq_zero] at hz
    have hne := pt_inj.ne (counter_simple.1 e)
    rcases no_third e v hz with rfl | rfl
    · exact hne (left_mem_openSegment_iff.mp h)
    · exact hne (right_mem_openSegment_iff.mp h)
  · intro e f hef
    exact (apart e f hef).elim separate (fun h => (separate h).symm)

end GraphPuzzles.VectorFlows
