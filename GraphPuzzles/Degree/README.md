# Brouwer degree at zero

Import `GraphPuzzles.Degree` and open `BrouwerDegree`. The construction works in every dimension on `Space n`, the real coordinate space `Fin n → ℝ`. An admissible pair consists of an open set with compact closure and a map continuous on the closure and nonzero on the boundary. The map is written on the whole coordinate space for Lean. Only its restriction to the closure is used.

The four properties in Section 5 of *Vector Flows with Arbitrary Norms* are the following theorems.

| Property | Lean theorem | Conclusion |
| --- | --- | --- |
| D1 | [Admissible.degree_sum](Properties.lean) | A finite disjoint family of open subsets containing all the zeros between them gives admissible restrictions and the sum of their degrees. |
| D2 | [degree_homotopy](Construction.lean) | A continuous homotopy avoiding zero on the boundary preserves degree. |
| D3 | [Admissible.degree_regular](Properties.lean) | Invertibility of the derivative at each zero gives finiteness of the zero set and the signed count. No differentiability elsewhere is required. |
| D4 | [Admissible.degree_change](Properties.lean) | Independent linear changes of source and target multiply the degree by the two orientation signs. |

The [consequences](Boundary.lean) include dependence only on boundary values, vanishing under a reflection and the contribution of a single nonsingular zero. [Properties](Properties.lean) also gives excision, normalisation on the identity and existence of a zero for nonzero degree.

## Construction

1. [Smooth approximation](Approx.lean) extends the map continuously from the closed domain, approximates it by a smooth map and subtracts a nearby regular value. The [boundary gap](Stability.lean) controls admissibility.
2. At a regular zero, [local inversion](Local.lean) and change of variables identify its contribution to the integral of a test function times the signed Jacobian. [Summing](Integral.lean) over disjoint neighbourhoods recovers the signed count multiplied by the integral of the test function.
3. [Pullback](Pullback.lean) of a top form on the target gives a divergence-free field on a cylinder. [Flux conservation](Flux.lean) follows by extending by zero in the spatial coordinates and applying the divergence theorem on a box. The support avoids the lateral boundary, so this step needs no smoothness of that boundary.
4. [Comparison](Bridge.lean) uses one smooth test function along the segment joining two sufficiently close approximations. Equality of the integrals implies equality of the signed counts. This defines the [degree](Construction.lean) and proves local constancy.
5. [Finite additivity](Finite.lean) and [linear changes of variables](Change.lean) pass from the signed count to the degree. [Linearisation](Linearization.lean) on disjoint balls around the zeros yields the [regular zero formula](RegularZeros.lean) with the hypotheses of D3.

The graph proof uses the earlier cyclic count modulo five. This library is independent of that argument. The equivariant comparison on the annulus and the Euclidean derivative calculation for the specific Petersen map are outside this library.

## Verification

Run the following commands at the repository root with the pinned Mathlib cache available.

```sh
lake --wfail build GraphPuzzles.Degree
lake env lean checks/Degree.lean
```

The [axiom checks](../../checks/Degree.lean) cover the four properties and six consequences. They are separate from the ten graph statements in the Comparator configuration.
