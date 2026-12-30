module

public import GraphPuzzles.VectorFlows.ChebyRound
public import GraphPuzzles.VectorFlows.ChebyBinary
public import GraphPuzzles.VectorFlows.FourCover
public import GraphPuzzles.VectorFlows.CardGrid

@[expose] public section

/-!
# Unit flows when the unit ball is a parallelogram

We take coordinates in a linear isometric copy of the maximum-norm plane.
The eight integral points of its unit sphere split into three classes
according to their nonzero pairs of binary residues. Conversely, the four corners of a unit square
give the point assignment for an oriented four-cycle double cover.
-/

namespace GraphPuzzles.VectorFlows

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Theorem 3.2(ii). In a plane with parallelogram unit ball, a cubic
graph admits a unit flow if and only if it is three-edge-colourable. -/
theorem square_iff (G : LoopMultigraph V E) (hG : Cubic G)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hX : Module.finrank ℝ X = 2) (hs : SquarePlane X) :
    HasUnitFlow G X ↔ ThreeEdgeColourable G := by
  constructor
  · intro hu
    obtain ⟨a, b, ha, hb, hn⟩ := square_binary hX hs hu
    exact colouring_of_binary hG ha hb hn
  · intro hc
    obtain ⟨T⟩ := square_embedding_of_plane hs
    exact unit_of_four (four_of_colouring G hG hc) (square_equilateral T)

end GraphPuzzles.VectorFlows
