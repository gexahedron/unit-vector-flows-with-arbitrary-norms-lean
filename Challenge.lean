module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card

/-!
# Vector Flows with Arbitrary Norms

Main results of Sections 2–5. The graph is finite and oriented. Parallel edges
are distinguished by their labels. A negative value reverses the chosen direction.
An edge contributes once at each end, so a loop contributes zero to divergence.
The statements allow empty and disconnected graphs where applicable.

Theorems 2.1, 3.2 and 3.5 are expressed by existence of the corresponding flows.
A square plane is a linear isometric copy of the real plane with maximum norm.
The last statement uses three rows of five directed edges on the Petersen graph.
-/

@[expose] public section

namespace GraphPuzzles

structure LoopMultigraph (V E : Type*) [Fintype V] [Fintype E] where
  endAt : E → Fin 2 → V

namespace LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- A labelled edge together with one of its two numbered ends. -/
abbrev HalfEdge (E : Type*) := E × Fin 2

/-- The incident vertex of a half-edge. -/
def vertex (G : LoopMultigraph V E) (h : HalfEdge E) : V := G.endAt h.1 h.2

/-- Half-edges incident with a vertex. A loop contributes both of its numbered ends. -/
def halfEdgesAt (G : LoopMultigraph V E) (v : V) :=
  {h : HalfEdge E // G.vertex h = v}

instance (G : LoopMultigraph V E) (v : V) : Fintype (G.halfEdgesAt v) :=
  Subtype.fintype fun h : HalfEdge E ↦ G.vertex h = v

/-- Degree counted in half-edge incidences. -/
def degree (G : LoopMultigraph V E) (v : V) : ℕ :=
  Fintype.card (G.halfEdgesAt v)

/-- The ends of every edge receive the same colour under every two-colouring
constant along the other edges. Loops satisfy this condition automatically. -/
def IsBridgeless (H : LoopMultigraph V E) : Prop :=
  ∀ e, ∀ c : V → Bool, (∀ f, f ≠ e → c (H.endAt f 0) = c (H.endAt f 1)) →
    c (H.endAt e 0) = c (H.endAt e 1)

end LoopMultigraph

namespace SixFlow

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : LoopMultigraph V E)

/-- The divergence (outflow minus inflow) of an edge function at a vertex, for the reference
orientation `endAt e 0 → endAt e 1`. -/
def div {A : Type*} [AddCommGroup A] (f : E → A) (v : V) : A :=
  (∑ e, if G.endAt e 0 = v then f e else 0) - ∑ e, if G.endAt e 1 = v then f e else 0

/-- A flow is an edge function of divergence zero at every vertex. -/
def IsFlow {A : Type*} [AddCommGroup A] (f : E → A) : Prop := ∀ v, div G f v = 0

end SixFlow

namespace VectorFlows

open SixFlow

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : LoopMultigraph V E)

def HasIntegerFlow (k : ℕ) : Prop :=
  ∃ f : E → ℤ, IsFlow G f ∧ ∀ e, 0 < |f e| ∧ |f e| < k

def HasUnitFlow (X : Type*) [NormedAddCommGroup X] : Prop :=
  ∃ f : E → X, IsFlow G f ∧ ∀ e, ‖f e‖ = 1

def HasSetFlow {X : Type*} [NormedAddCommGroup X] (S : Set X) : Prop :=
  ∃ f : E → X, IsFlow G f ∧ ∀ e, f e ∈ S

def Cubic : Prop := ∀ v, G.degree v = 3

def Bipartite : Prop := ∃ c : V → Bool, ∀ e, c (G.endAt e 0) ≠ c (G.endAt e 1)

def ThreeEdgeColourable : Prop :=
  ∃ c : E → Fin 3, ∀ v, Function.Injective (fun h : G.halfEdgesAt v => c h.val.1)

def SquarePlane (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ x y : X, ∀ a b : ℝ, ‖a • x + b • y‖ = max |a| |b|

def StrictNorm (X : Type*) [NormedAddCommGroup X] : Prop :=
  ∀ x y : X, ‖x‖ = 1 → ‖y‖ = 1 → x ≠ y → ‖x + y‖ < 2

variable {X : Type*} [NormedAddCommGroup X]

def UnitSet (S : Set X) : Prop := ∀ x ∈ S, ‖x‖ = 1 ∧ -x ∈ S

def Equilateral (p : Fin 4 → X) : Prop := ∀ i j, i ≠ j → ‖p i - p j‖ = 1

def Differences (p : Fin 4 → X) : Set X :=
  {u | ∃ i j, i ≠ j ∧ p i - p j = u}

def Universal (S : Set X) : Prop := ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
  (G : LoopMultigraph V E), HasIntegerFlow G 4 → HasSetFlow G S

/-- Label the triangle cyclically, followed by its three edges to vertex 3. -/
def k4 : LoopMultigraph (Fin 4) (Fin 6) :=
  ⟨![![0, 1], ![1, 2], ![2, 0], ![0, 3], ![1, 3], ![2, 3]]⟩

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

/-- A negative value reverses the reference direction of the edge. -/
def HasCircularFlow {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : LoopMultigraph V E) (r : ℝ) : Prop :=
  2 ≤ r ∧ ∃ f : E → ℝ, IsFlow G f ∧ ∀ e, 1 ≤ |f e| ∧ |f e| ≤ r - 1

end VectorFlows
end GraphPuzzles

namespace GraphPuzzles.VectorFlows.Palomar

open SixFlow
open scoped ENat Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : LoopMultigraph V E)

/-- Theorem 2.1. A flow in the closed annulus of radii one and two. -/
theorem theorem_2_1 (hG : G.IsBridgeless)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : 2 ≤ Module.finrank ℝ X) :
    ∃ f : E → X, IsFlow G f ∧ ∀ e, 1 ≤ ‖f e‖ ∧ ‖f e‖ ≤ 2 := by
  sorry

/-- Proposition 3.1. A nowhere-zero integer three-flow gives a unit flow. -/
theorem proposition_3_1 (hG : HasIntegerFlow G 3)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : 2 ≤ Module.finrank ℝ X) :
    HasUnitFlow G X := by
  sorry

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Theorem 3.2. The two alternatives for cubic graphs in a normed plane. -/
theorem theorem_3_2 [FiniteDimensional ℝ X] (hg : Cubic G) (hX : Module.finrank ℝ X = 2) :
    (¬ SquarePlane X → (HasUnitFlow G X ↔ Bipartite G) ∧ (Bipartite G ↔ HasIntegerFlow G 3)) ∧
    (SquarePlane X → (HasUnitFlow G X ↔ ThreeEdgeColourable G)) := by
  sorry

/-- Corollary 3.4. Every unit flow on an uncolourable cubic graph spans at least three dimensions. -/
theorem corollary_3_4 (hg : Cubic G) (hc : ¬ ThreeEdgeColourable G)
    (f : E → X) (hf : IsFlow G f) (hu : ∀ e, ‖f e‖ = 1) :
    3 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range f)) := by
  sorry

/-- Theorem 3.5. The criterion for maximum degree four in a strictly convex plane. -/
theorem theorem_3_5 [FiniteDimensional ℝ X] (hd : ∀ v, G.degree v ≤ 4)
    (hX : Module.finrank ℝ X = 2) (hs : StrictNorm X) :
    HasUnitFlow G X ↔ HasIntegerFlow G 3 := by
  sorry

/-- Corollary 3.6. A simple plane graph on ten vertices with circular flow number
seven halves and no unit flow in a strictly convex normed plane. -/
theorem corollary_3_6 :
    IsSimpleGraph counterGraph ∧ HasPlaneDrawing counterGraph ∧
    (∀ v, counterGraph.degree v ≤ 4) ∧ IsLeast {r | HasCircularFlow counterGraph r} (7/2) ∧
    ∀ (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y],
      Module.finrank ℝ Y = 2 → StrictNorm Y → ¬ HasUnitFlow counterGraph Y := by
  sorry

open scoped ENNReal in
/-- Corollary 3.6 for ℓᵖ. For each finite p greater than one there is a positive gap above two. -/
theorem corollary_3_6_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hfin : p < ∞) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (r : ℝ) (f : Fin 17 → PiLp p (fun _ : Fin 2 => ℝ)),
      IsFlow counterGraph f → (∀ e, 1 ≤ ‖f e‖ ∧ ‖f e‖ ≤ r - 1) → 2 + ε ≤ r := by
  sorry

/-- Theorem 4.3. Testing a set on the complete graph of order four suffices.
The minimum counts vectors individually, including both signs. -/
theorem theorem_4_3 [FiniteDimensional ℝ X] (hX : 3 ≤ Module.finrank ℝ X) :
    (∀ S : Set X, UnitSet S → (Universal S ↔ HasSetFlow k4 S) ∧
      (HasSetFlow k4 S ↔ ∃ p : Fin 4 → X, Equilateral p ∧ Differences p ⊆ S)) ∧
    IsLeast {n : ℕ∞ | ∃ S : Set X, UnitSet S ∧ Universal S ∧ S.encard = n}
      (if SquarePlane X then 8 else 12) := by
  sorry

/-- Corollary 4.4. This covers all graphs with a nowhere-zero integer four-flow
and, in particular, all three-edge-colourable cubic graphs. -/
theorem corollary_4_4 [FiniteDimensional ℝ X] (hX : 3 ≤ Module.finrank ℝ X) :
    (HasIntegerFlow G 4 → HasUnitFlow G X) ∧
    (Cubic G → ThreeEdgeColourable G → HasUnitFlow G X) := by
  sorry

/-- Theorem 5.1. A, B and C give the values on vⱼ → vⱼ₊₁, wⱼ → wⱼ₊₂ and
vⱼ → wⱼ. The two equations are conservation at vⱼ and wⱼ respectively.
Only the supplied norm N measures lengths. -/
theorem theorem_5_1 (N : Seminorm ℝ (EuclideanSpace ℝ (Fin 3)))
    (hN : ∀ x, x ≠ 0 → 0 < N x) :
    ∃ A B C : Fin 5 → EuclideanSpace ℝ (Fin 3),
      (∀ j, N (A j) = 1 ∧ N (B j) = 1 ∧ N (C j) = 1 ∧
        A (j - 1) - A j = C j ∧ B j - B (j - 2) = C j) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range C)) = 2 := by
  sorry

end GraphPuzzles.VectorFlows.Palomar
