module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Determinant

@[expose] public section

/-!
# Admissible maps and the signed count at regular zeros

The degree is taken at zero, with the same orientation in source and target.
On the coordinate space we use the maximum norm, so boxes are particularly
convenient for the divergence theorem.
-/

noncomputable section

namespace BrouwerDegree

abbrev Space (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

/-- A bounded open domain and a map continuous up to its boundary. -/
structure Admissible (U : Set (Space n)) (f : Space n → Space n) : Prop where
  isOpen : IsOpen U
  compact : IsCompact (closure U)
  cont : ContinuousOn f (closure U)
  free : ∀ x ∈ frontier U, f x ≠ 0

def jac (f : Space n → Space n) (x : Space n) : ℝ := (fderiv ℝ f x).det

def zeros (U : Set (Space n)) (f : Space n → Space n) : Set (Space n) :=
  {x | x ∈ U ∧ f x = 0}

/-- The regular approximations used to define the degree. -/
structure Regular (U : Set (Space n)) (f : Space n → Space n) : Prop
    extends Admissible U f where
  smooth : ContDiff ℝ 2 f
  nonsing : ∀ x ∈ zeros U f, jac f x ≠ 0

def sgn (x : ℝ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

open scoped Classical in
def zeroSet (U : Set (Space n)) (f : Space n → Space n) : Finset (Space n) :=
  if h : (zeros U f).Finite then h.toFinset else ∅

def count (U : Set (Space n)) (f : Space n → Space n) : ℤ :=
  ∑ x ∈ zeroSet U f, sgn (jac f x)

def Near (U : Set (Space n)) (f g : Space n → Space n) (ε : ℝ) : Prop :=
  ∀ x ∈ closure U, dist (f x) (g x) < ε

end BrouwerDegree
