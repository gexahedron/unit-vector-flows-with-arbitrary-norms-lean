module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

@[expose] public section

/-!
# Unit vector flows on the Petersen graph

The Euclidean structure on the coordinate space is auxiliary. Every length in
the flow equations is measured by the supplied real seminorm, assumed positive
off the origin in the existence theorem.
-/

noncomputable section

namespace GraphPuzzles.UnitFlows

open scoped InnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 3)

def Positive (N : Seminorm ℝ E) : Prop := ∀ x, x ≠ 0 → 0 < N x

def Strict (N : Seminorm ℝ E) : Prop :=
  ∀ x y, N x = 1 → N y = 1 → x ≠ y → N (x + y) < 2

/-- The edges oriented from vⱼ to vⱼ₊₁, wⱼ to wⱼ₊₂ and vⱼ to wⱼ,
respectively. The last two equations are conservation at vⱼ and wⱼ. -/
def IsFlow (N : Seminorm ℝ E) (A B C : Fin 5 → E) : Prop :=
  ∀ j, N (A j) = 1 ∧ N (B j) = 1 ∧ N (C j) = 1 ∧
    A (j - 1) - A j = C j ∧ B j - B (j - 2) = C j

/-- A unit normal specifies the common linear plane of the spokes. -/
def Coplanar (C : Fin 5 → E) : Prop :=
  ∃ u : E, ‖u‖ = 1 ∧ ∀ j, ⟪u, C j⟫_ℝ = 0

def HasFlow (N : Seminorm ℝ E) : Prop :=
  ∃ A B C : Fin 5 → E, IsFlow N A B C ∧ Coplanar C

end GraphPuzzles.UnitFlows
