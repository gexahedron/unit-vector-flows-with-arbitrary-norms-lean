module

public import GraphPuzzles.Graph.LoopMultigraph
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Flow definitions for the ten comparison statements

All graph predicates and the two labelled graphs used by the comparison
are defined here. The standalone Challenge reproduces this section after
the elementary definitions of a graph and its half-edges.
-/

namespace GraphPuzzles

namespace LoopMultigraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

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
