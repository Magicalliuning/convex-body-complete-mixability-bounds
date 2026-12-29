# Four copies for every two-sided corner cut

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. December 2026.

## Result

For **any** p,q in (0,1), let K be the convex hull of

    (0,0), (1,0), (1,p), (q,1), (0,1).

The normalized area law on K admits a four-copy coupling of constant vector sum. The fractions may vary independently. Invertible affine images are included. Intrinsically, in a counterclockwise labeling ABCDE, the conditions AB ∥ DE and AE ∥ BC suffice. [SkewFour.lean](SkewFour.lean) proves these versions. The theorem `parallel_four` returns the original Left to Solve predicate. For this family the all-count question is now equivalent to the two counts 3 and 5.

The earlier [equal-cut theorem](AllBevels.md) treats p=q at all copy counts. For unequal fractions, neither three nor five copies are asserted here. No priority or external acceptance is claimed.

## Two four-point columns

Write g for the area centroid. Use columns X=(A,B,D,U) and Y=(A,C,E,V), where U and V complete their respective sums to 4g. The actual proof checks a common column sum and invokes the fact that any joint law with constant sum forces that sum to equal four times the centroid.

The two types of tables use two copies of X with one of Y, or two of Y with one of X. Consider the first type. Partition the four entries of X into two complementary edges. There are three possible partitions. Each triangle row consists of one edge and one point of Y. For every partition prescribe nonnegative weights on its two edges at the four receiving labels. Require the following.

1. The total at a receiving label, summed over edges and partitions, is the same for all four labels.
2. Within a partition the two edges have the same total weight.
3. Within a partition the combined weight at a single label is at most that edge total.

Conditions 2 and 3 allow the two complementary edges to be assigned to distinct labels. Condition 1 lets two such pairs occupy all four labels. [TwinDual](TwinDual.lean) and [TwinRows](TwinRows.lean) adapt the author's earlier four-entry allocation argument. They prove the dual inequality directly, via a minimum over assignments to two labels. [TwinBalance](TwinBalance.lean) converts it to a signed sum of triangle boundaries and combines the two orientations.

## A two-variable algebraic certificate

Swapping coordinates handles the other ordering, so take 0<q<p<1. Put

    x=(p−q)/(1−p),  y=q/(1−p),  z=1+x+y.
    p=(x+y)/z,      q=y/z.

In these positive coordinates multiply all vertices by one common positive polynomial to remove denominators. The proof uses 23 nonzero row weights. Each is a signed row coefficient multiplied by a signed doubled area. Polynomial identities ensure the allocation constraints in both directions, zero total on every interior edge and the same positive multiple of the boundary on every exterior edge. The signs needed for the inequalities follow from nonnegative integer coefficients in x and y.

* [BiEval](BiEval.lean) verifies polynomial algebra on nested integer lists in the Lean kernel.
* [BivariateData](BivariateData.lean) records the proposed coefficients and checks products and signs. [BiRows](BiRows.lean) checks the allocation equalities and inequalities.
* [SkewBody](SkewBody.lean) and [BiGeometry](BiGeometry.lean) check the convex geometry, extra points, sums and actual determinants.
* [BiMatch](BiMatch.lean) and [BiIdentity](BiIdentity.lean) attach the weights to the corresponding triangles and verify boundary cancellation.

Numerical linear programming suggested which rows to retain. Fraction-free elimination and a rational choice of the remaining free parameter gave the polynomials. Only the explicit certificate is needed for verification. This uses common barycentric interpolation following [Grunspan v2](https://zenodo.org/records/25563853). See [SkewAudit](SkewAudit.lean) and the [reproduction instructions](README.md#reproduction).
