# Four-copy mixability beyond the weighted pair criterion

Liuning Peng (Magicalliuning) with OpenAI Codex assistance. December 2026.

Let K have the counterclockwise vertices

    a=(0,0), b=(31/32,0), c=(31/32,1/32),
    d=(1/32,31/32), e=(0,31/32).

Its area is 511/1024 and its area centroid is (m,m) with m=10891/32704. The uniform law is **four-completely mixable**. Yet for the three contacts a, b and j=(0,2m), every admissible [weighted reflection scheme](Weights.md) falls strictly below 2|K|/4. The three points are affinely independent and span the centroid convexly.

## Positive result

[TrimPositive.lean](TrimPositive.lean) checks thirteen four-row tables using permutations of the two columns (a,b,d,u) and (a,c,e,v). Here

    u=(2715/8176,5941/16352),    v=(5941/16352,2715/8176).

The sums are four times the centroid. Every row gives a nondegenerate triangle. The nonnegative rational linear combination in the file cancels the internal edge contributions and yields the boundary integral for K. The proof then applies the [edge test](lib/PentagonCriterion.lean), based on common barycentric interpolation as in [Grunspan v2](https://zenodo.org/records/25563853). Numerical search selected tables and exact rational arithmetic supplied candidate coefficients. Lean checks the full certificate and uses no external solver.

## Limitation of the two-free-coordinate method

[HitBound.lean](HitBound.lean) proves a bound for any copy count n=k+2. Let U meet at least one end of every pair left by an admissible k-term contact prefix. The total of all integrated weights is at most 2|U|. Indeed the load at a point is the sum of outgoing and incoming weights there. On each reflection domain the load from that reflection is symmetric, so at least half its integral lies in U. Summing and using the pointwise load bound gives the claim.

In the present example take U to be the union inside K of

* 0 ≤ x ≤ 4m−31/32 with m ≤ y ≤ 2m,
* x+y ≥ 6m−1,
* y=0.

The prefixes aa and bb have no completion. For aj the sum of the two remaining coordinate sums is 6m, so the diagonal strip contains both points. For jj both lie on the horizontal axis. For ab and bj each x coordinate is at most 4m−31/32. The y coordinates sum to 4m or 2m respectively. In the first case they are both at least 4m−31/32 > m, so take the smaller. In the second take the larger. In either case the rectangle meets the pair.

By the rectangle and strip bounds,

    |U| ≤ (4m−31/32)m + (2−6m) < |K|/4.

[TrimShape](TrimShape.lean) and [TrimMask](TrimMask.lean) verify the coordinates, all contact prefixes and the strict inequality. [TrimAudit](TrimAudit.lean) combines the conclusions for this example and the [previous three-copy example](Limit.md). Thus each of n=3,4 has a pentagon with the required joint law for which the universal weighted pair criterion fails. The five-copy version of that criterion remains open here.

See [reproduction instructions](README.md#reproduction). These results do not disprove Wang's conjecture or its relaxed marginal reductions.
