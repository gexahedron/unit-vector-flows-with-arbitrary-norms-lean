# Vector Flows with Arbitrary Norms

This Lean 4.37.1 project formalises the main results of Sections 2–5 of the manuscript *Vector Flows with Arbitrary Norms* (v4). The [Challenge](Challenge.lean) gives the statements using only Mathlib. The [Solution](Solution.lean) proves the same ten declarations from the [library](GraphPuzzles.lean).

A flow assigns a vector to each directed edge so that at every vertex the sum of incoming values equals the sum of outgoing values. A **unit flow** has all its values on the unit sphere of the chosen norm. The graph model allows parallel edges and counts each end of an edge separately. Reversing an edge negates its value. This lets us keep a fixed orientation throughout.

## Results

| Manuscript | What Lean proves | Proof |
| --- | --- | --- |
| Theorem 2.1 | In dimension at least two every bridgeless graph has a flow with all norms between one and two. | [Uniform](GraphPuzzles/VectorFlows/Uniform.lean) |
| Proposition 3.1 | A nowhere-zero integer three-flow gives a unit flow for every norm in dimension at least two. | [Uniform](GraphPuzzles/VectorFlows/Uniform.lean) |
| Theorem 3.2 | A cubic graph admits a unit flow in a normed plane exactly when it is bipartite, except for a parallelogram unit ball, where the criterion is three-edge-colourability. In the first case bipartiteness is equivalent to a nowhere-zero integer three-flow. | [Plane](GraphPuzzles/VectorFlows/Plane.lean) · [Cheby](GraphPuzzles/VectorFlows/Cheby.lean) |
| Corollary 3.4 | On a cubic graph with no three-edge-colouring every unit flow spans at least three dimensions. | [Span](GraphPuzzles/VectorFlows/Span.lean) · [Plane](GraphPuzzles/VectorFlows/Plane.lean) |
| Theorem 3.5 | In a strictly convex normed plane a graph of maximum degree at most four admits a unit flow exactly when it admits a nowhere-zero integer three-flow. | [Strict](GraphPuzzles/VectorFlows/Strict.lean) · [Plane](GraphPuzzles/VectorFlows/Plane.lean) |
| Corollary 3.6 | A specific simple planar graph on ten vertices has circular flow number 7/2 and no unit flow in any strictly convex normed plane. | [Drawing](GraphPuzzles/VectorFlows/CircularDrawing.lean) · [Circular](GraphPuzzles/VectorFlows/Circular.lean) |
| Corollary 3.6, last assertion | For each finite p greater than one there is a positive gap above two for the flow number in the ℓᵖ plane. | [CircularGap](GraphPuzzles/VectorFlows/CircularGap.lean) |
| Theorem 4.3 | In dimension at least three an antipodally closed set of unit vectors supports every graph with a nowhere-zero four-flow exactly when it supports K₄, equivalently when it contains all ordered differences of four unit equilateral points. The minimum size is eight if a plane has a parallelogram unit ball and twelve otherwise. | [FourCover](GraphPuzzles/VectorFlows/FourCover.lean) · [Petty](GraphPuzzles/VectorFlows/Petty.lean) · [Card](GraphPuzzles/VectorFlows/Card.lean) |
| Corollary 4.4 | Every graph with a nowhere-zero four-flow, in particular every three-edge-colourable cubic graph, admits a unit flow for every norm in dimension at least three. | [FourCoverCore](GraphPuzzles/VectorFlows/FourCoverCore.lean) · [ChebyBinary](GraphPuzzles/VectorFlows/ChebyBinary.lean) |
| Theorem 5.1 | For every norm on real three-space the Petersen graph admits a unit flow whose five spokes span a plane. | [Petersen](GraphPuzzles/VectorFlows/Petersen.lean) · [proof guide](GraphPuzzles/UnitFlows/README.md) |

## Brouwer degree

The separate [degree library](GraphPuzzles/Degree/README.md) proves all four properties D1–D4 used in Section 5 for bounded open sets in real coordinate space. It also proves vanishing under a reflection and the contribution of a single nonsingular zero. Import `GraphPuzzles.Degree` to use these results. The Petersen proof and the ten comparison statements are independent of this library.

## Checking the statements

```sh
lake exe cache get
lake --wfail build Solution GraphPuzzles.Degree
lake env lean checks/Axioms.lean
lake env lean checks/Degree.lean
python3 checks/sources.py
```

The [axiom checks](checks/Axioms.lean) require exactly `propext`, `Classical.choice` and `Quot.sound` for each result. The deliberate `sorry` declarations occur only in the independent Challenge. The proof library and Solution have none.

For a fresh Linux checkout with Bubblewrap and unprivileged user namespaces available, run

```sh
bash checks/compare.sh
```

The script uses the toolchain's Comparator and registers NanoDa and con-ron in a temporary copy of [comparator.json](comparator.json). The committed configuration uses the ordinary Palomar root layout. [formalization.yaml](formalization.yaml) describes scope, sources and provenance. The [private CI workflow](.github/workflows/verify.yml) runs the comparison without submitting anything to a registry.

## Proof choices and scope

* [The graph definitions](GraphPuzzles/Graph/FlowModel.lean) allow disconnected graphs, loops and empty graphs. For the upper bounds we exhibit a feasible flow. For the circular number we prove that 7/2 is the least feasible value. For the minimum in Theorem 4.3 we use extended cardinality, so infinite sets are included. A square plane is given by two vectors whose linear combinations have the maximum norm in those coordinates.
* [The integer flow results](GraphPuzzles/SixFlow) include the needed part of Thomassen’s decomposition (Lemma 2.3), Tutte’s lifting theorem and Seymour’s six-flow theorem (Lemma 2.4). Lemmas 2.2 and 2.5 supply an equilateral triangle and the ten possible combinations up to sign.
* [The circle argument](GraphPuzzles/VectorFlows/Brass.lean) proves the colouring needed in Lemma 3.3 by following the unit hexagons meeting at exceptional directions. It uses the geometry of long supporting segments in Brass’s argument. At a cubic vertex the three outward values have the same colour. [Integral rounding](GraphPuzzles/VectorFlows/ChebyRound.lean) for the square case follows from Hoffman’s circulation theorem. For Corollary 3.4, Proposition 3.1 in the maximum-norm plane and the square case of Theorem 3.2 give the needed colouring of a cubic bipartite graph.
* Corollary 3.6 uses the orientation and values in the figure. The proof stores twice these values as integers and divides by two once. A straight-line drawing is verified by signed areas. Strict convexity and compactness give the final assertion for ℓᵖ.
* The proof of Lemma 4.1 turns a half-plane about one side of a unit triangle. The common unit neighbours of the two ends in each half-plane form a segment, possibly a point. Connectedness and the intermediate value theorem give a fourth point. For Lemma 4.2 the construction uses the direction from a four-flow to a cover, with Zhang’s signed indicators.
* Theorem 5.1 uses the existing cyclic proof in [UnitFlows](GraphPuzzles/UnitFlows), with a new [span argument](GraphPuzzles/UnitFlows/Spokes.lean). It keeps the two pentagons, the deformation through strictly convex norms and the twice-rotating frame. An oriented count modulo five takes the place of the manuscript’s Brouwer degree calculation. The comparison claims the theorem itself. It excludes the separate degree lemmas and the Euclidean derivative calculation.
* The scope is finite graphs. The discussion of infinite graphs and the open questions are outside the comparison.

## Provenance

Nikolay Ulyanov maintains this formalisation. The graph and integer-flow modules come from [graph-puzzles-lean](https://github.com/gexahedron/graph-puzzles-lean/tree/a0fe8138724fb398b312110ec98941b4f9c9bf98/GraphPuzzles). The Petersen modules come from the earlier local Lean project *Unit vector flows on the Petersen graph*. The repository includes all required proof sources and depends only on the pinned Mathlib package and its dependencies. OpenAI Codex agents adapted the earlier development, wrote the new proofs and prepared the comparison.

[Apache License 2.0](LICENSE)
