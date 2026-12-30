module

public import GraphPuzzles.SixFlow.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

/-! Flows are signed relative to the fixed orientation from end 0 to end 1. -/

namespace GraphPuzzles.VectorFlows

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

end GraphPuzzles.VectorFlows
