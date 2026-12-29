# A common separating test on a positive fraction of every sufficiently fine grid

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. See [the project notes](README.md) for sources and reproduction. This reduction applies to arbitrary full-dimensional convex pentagons.

## Statement

For real parameters z = (u,v,p,q) define K(z) as the hull of

    (0,0), (u,−p), (1,0), (0,1), (−q,v).

Use the following strict domain D.

    0 < u,v < 1,   0 < q < p,   pq < uv,
    p(1+q) + v(1−u) < 1,      q(1+p) + u(1−v) < 1.

The last two inequalities also imply p,q < 1. At resolution N take all four-tuples of integers between 0 and N−1, divided by N in each coordinate. Counts refer to parameter tuples in this grid, with no identification of affinely related bodies.

**Equivalence.** An actual counterexample to complete mixability for some planar convex pentagon and some copy count at least three exists if and only if there are a single count n in {3,4,5}, a single continuous real-valued function f on the plane and an integer K ≥ 1 such that, for every N ≥ K, at least ⌊N/K⌋⁴ grid points z in D satisfy both conditions below.

1. The integral of f against the normalized area law on K(z) is strictly negative.
2. Every n-tuple in K(z) with sum n times the area centroid has strictly positive sum of f-values.

See [frequent_counterexample and strict_violation](GridReduction.lean). The set `excludes` uses the unnormalized integral, which has the same sign, and the complement of the compactly parametrized set `low`. A witness at any such grid point gives a pentagon within the original hypothesis. The count, function and K in this statement are existential, and no upper bound on K is supplied.

**Consequence for sufficient tests.** For n = 3, 4 and 5 separately, choose any sound sufficient condition. For every positive integer K it is enough to exhibit some N ≥ K for which the number of points in D missed by the condition is strictly less than ⌊N/K⌋⁴. The three counts may use different N. In particular, uncovered sets of asymptotically zero relative size along an unbounded sequence would suffice. The Lean statement `sparse_sufficient` uses the explicit floor bound. The theorem `sparse_tests` instantiates the sufficient condition with the existing four-column criterion, affine neighborhood and count-specific geometric tests.

No estimate meeting this requirement has yet been proved for the proposed tests. A miss of a sufficient condition does not certify a counterexample. Single-grid evidence cannot establish the required asymptotics.

## Proof

**Geometry.** Select a triangle of largest area among the five vertex triangles having exactly one polygon side. Use an affine change of frame to put its vertices at (0,0), (1,0), (0,1). Two vertices remain, one beyond each coordinate axis. Maximality within those five triangles gives the weak forms of the four upper bounds on u,v and the last two expressions. Reflect and reverse the labeling if needed to put q ≤ p. Both orientations are covered by the normalized measure transport. The full polygon has area ratio 1+p+q relative to this triangle. [SkipFrame.lean](SkipFrame.lean) and [SkipNormalize.lean](SkipNormalize.lean) also give

    |p−q| ≤ 5 − (1+p+q)².

Equality in (1+p+q)² = 5 requires and is implied by u = v = 1, p = q and p²+p = 1. For related background on the extremal area question, see [G. Tsintsifas](https://gtsintsifas.com/wp-content/uploads/pentagonB.pdf). This argument selects among a specified five triangles and does not assume that the largest of all ten vertex triangles belongs to that set.

**Limits and strictness.** [SkipContinuous.lean](SkipContinuous.lean) and [SkipClosed.lean](SkipClosed.lean) adapt the author's earlier compact parametrization and continuous duality proof. For each fixed test, the unnormalized integral is continuous by fan triangulation. A balanced tuple with nonpositive sum of test values can be parametrized by a product of compact simplices. Its existence defines a closed set. Intersecting the resulting closed conditions for all tests gives exact mixability on the domain.

[StrictShapes.lean](StrictShapes.lean) approaches every allowed weak shape by (tu,tv,tp,t²q), with 0 < t < 1 tending to 1. Indeed, scaling all four parameters by t changes the first upper expression to t times its old value plus t(1−t)(uv−pq), which is at most t+t(1−t) < 1. The second obeys the same estimate. Decreasing the smaller ear once more makes q < p strict. Thus a failure persists at some strict shape.

**Counting.** One test with strict separation at that strict shape works on a nonempty open set. Inside a sufficiently small box there, [Grid.lean](Grid.lean) starts each coordinate at the floor of N times a fixed coordinate and takes ⌊N/K⌋ consecutive grid positions. Their Cartesian product gives the lower bound for every sufficiently large N. Finally, the usual addition rule for copy counts ensures that only 3, 4 and 5 have to be considered.
