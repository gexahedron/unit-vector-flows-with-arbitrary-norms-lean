# Unit flows on the Petersen graph

[Theorem 5.1](../VectorFlows/Petersen.lean) gives unit vectors on all
fifteen edges, conservation at all ten vertices and spoke span of dimension
exactly two. The proof in [Spokes.lean](Spokes.lean) sums the five outer
equations and excludes a line. Five unit vectors on a line are five signed
copies of a single vector. Their signs cannot sum to zero.

```lean
import GraphPuzzles.VectorFlows.Petersen

#check GraphPuzzles.VectorFlows.petersen_spokes
#check GraphPuzzles.VectorFlows.petersen_numbered
#print axioms GraphPuzzles.VectorFlows.petersen_spokes
```

The first theorem takes a real seminorm on `EuclideanSpace ℝ (Fin 3)`
and a proof that it is positive off zero. The ambient Euclidean metric
provides coordinates, compactness and orthogonal frames. The supplied
norm measures every edge. The second theorem transports the result by
a linear equivalence to any three-dimensional real normed space.

[Numbered.lean](Numbered.lean) checks both ends of all fifteen edges against
the shared [Petersen graph](../Graph/Petersen.lean). The three edge blocks
are the outer circuit (0–4), spokes (5–9) and inner circuit (10–14).
[Graph.lean](Graph.lean) proves that zero net outflow is equivalent to
the paper's two cyclic equations

$$
A_{j-1}-A_j=C_j=B_j-B_{j-2},\qquad j\in\mathbb Z/5\mathbb Z.
$$

## Proof guide

Lean proves the theorem by a variant of the paper's cyclic argument.
It keeps the two polygons, the deformation of the norm and the twice-rotating
frame. A count of oriented edges modulo five replaces the Brouwer degree
calculation. Only the regular configuration on the fixed square is needed.
The uniqueness and derivative assertions of Lemma 5.4 are
outside the scope of this proof.

| Mathematical step | Key declarations in `GraphPuzzles.UnitFlows` |
| --- | --- |
| The strictly convex boundary lemma | [`boundary`](Boundary.lean) |
| The mean-zero primitives and the regular radii | [`p_sub`, `q_sub`, `norm_p_regular_lt_one`, `norm_q_regular_lt_one`](Polygon.lean) |
| Reading a flow at a zero and bounding the translations | [`test_zero`](Extract.lean), [`test_bounds`](Bounds.lean) |
| Continuity and relabelling | [`frame_rotate`](Frame.lean), [`test_continuous`, `test_turn`](Test.lean) |
| Euclidean signs on the fixed square | [`test_pole`](Fixed.lean) |
| A zero forced by the cyclic symmetry | [`cyclic_zero`](CyclicZero.lean) |
| The strictly convex case and the limit | [`strict_hasFlow`, `hasFlow`](Existence.lean), [`of_strict`](Compactness.lean) |

### The extension

Write a parameter as $x=(s,z,a,b,u,v)$ with five real offsets, three
complex numbers and two real heights. The horizontal centres are $La,Lb$,
and the heights are $L(1+u)/2,L(1+v)/2$. The [gauge](Gauge.lean) is

$$
g(x)=\max\left\{|z|,|a|,|b|,|u|,|v|,
       \max_j\frac{s_j-s_{j+1}}{2\pi/5}\right\}.
$$

The offsets need no mean-zero constraint because the cones below avoid
the kernel of $g$. For small $\varepsilon>0$ set

$$
y=\frac{x}{\max(\varepsilon,g(x))},\qquad
t=\min\{1,\max\{2-g(x)/\varepsilon,0,2|y_z|-1\}\}.
$$

[Extension.lean](Extension.lean) evaluates the [test map](Config.lean)
at $y$ for the norm $(1-t)|\cdot|+tN$. Its components are the complex
mean of the spokes and two lists of five length errors. When $t=1$ a
zero gives the desired flow. Otherwise $g(y)=1$ and $|y_z|<1$. A zero
would force the two centres and both heights strictly inside their
bounds and all angular gaps positive, giving $g(y)<1$.

On $g(x)\ge 2\varepsilon$, multiplication of $z$ by $\omega$ induces a
two-step relabelling of the spokes when paired with the shift of $s$
by two and multiplication of $a,b$ by $\omega^{-2}$. Here $\omega$ is
the primitive fifth root in [Roots.lean](Roots.lean). The frame rotates
by twice the argument of $y_z$ for $|y_z|\ge 1/2$. Inside that disc the
metric on this region is Euclidean, so the choice of frame drops out.

### Why a zero is unavoidable

Assume the extension misses zero. At a target value $(m,\alpha,\beta)$,
[Labels.lean](Labels.lean) chooses a maximizing score among the signed
sums of each row, the deviations $5\alpha_j-\sum_i\alpha_i$ and their
$\beta$ counterparts, and the five projections
$\operatorname{Re}(\omega^{-j}m)$. Ties are resolved equivariantly.
The maximum is positive. At most two signed sums, four deviations per row
and two projections can tie for the maximum, giving at most twelve
labels in a sufficiently small neighbourhood. Any admissible set of
three or more labels has an orbit of size five.

Start with the positively oriented square in the $(u,v)$ plane.
The signs on its four sides imply that the signed count of edges
from the positive $\alpha$ label to the positive $\beta$ label is one
on sufficiently fine subdivisions. [Square.lean](Square.lean) proves
this by telescoping a potential on each side.

Let $T$ be the cyclic action, $\Delta=T-1$ and
$\Sigma=1+T+T^2+T^3+T^4$. Starting at the square, cone each cycle
and apply $\Delta$ in odd dimensions and $\Sigma$ in even dimensions
to obtain the next cycle. The operators annihilate each other.
[Geometry.lean](Geometry.lean) proves the first ten cones avoid the
kernel of $g$. In the first four steps some angular coordinate is still
missing. Each subsequent pair uses a new complex coordinate, where a
fifth root of unity cannot be opposite the positive real axis.
[Collar.lean](Collar.lean) then gives a common $\varepsilon$ making all
ten cones lie in the equivariant region. The last cone fills the
eleven-dimensional cycle without a symmetry requirement.

On the target, start with the oriented edge cochain $f_1$ just counted.
[Cochain.lean](Cochain.lean) constructs alternating cochains over
$\mathbb Z/5\mathbb Z$ satisfying $\delta f_n=\Delta f_{n+1}$ for odd
$n$ and $\delta f_n=\Sigma f_{n+1}$ for even $n$, through $n=10$.
A phase on each free orbit supplies these lifts. The top coboundary
$\delta f_{11}$ vanishes because thirteen entries must repeat a label.
[Subdivision.lean](Subdivision.lean) and [Fine.lean](Fine.lean) justify
using these identities after a common number of barycentric subdivisions.
Evaluating successively on the cones now gives zero for the initial edge
count, contradicting one. See [Chains.lean](Chains.lean) and
[Obstruction.lean](Obstruction.lean).

Finally, add a positive multiple of the Euclidean norm and let the
coefficient decrease to zero. Taking a joint convergent subsequence of
the fifteen vectors and a unit normal preserves the plane condition.
