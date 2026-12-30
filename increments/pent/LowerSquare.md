# Five copies throughout the lower square of cut parameters

Liuning Peng (Magicalliuning), with AI assistance in the earlier certificate construction and OpenAI Codex assistance in completing and verifying the proof. December 2026.

For K(u,v) the convex hull of O=(0,0), B=(1,0), C=(1,u), D=(v,1) and E=(0,1), [`five_lower_square`](SkewFiveAX.lean) proves complete mixability of the normalized area law for five copies whenever **0 < u,v ≤ 6/25**. The parameters can approach zero independently. Neither coordinate is allowed to vanish.

Let (S,T) be five times the area centroid. On 0 < v < u < 6/25 the proof uses the chart

    u = 6x / (25(1+x)),       v = uy / (1+y),       x,y > 0.

The two columns are

    O, B, D, (S−1−v,0), (0,T−1)
    O, C, E, (S−1,0),   (0,T−1−u).

Both sum to (S,T). The column conditions in [SkewFiveBase.lean](SkewFiveBase.lean) and [the coordinate checks](SkewFiveAX.lean) put all entries in K. [The axis lemmas](SkewAxis.lean) also cover coincident segment endpoints. The [integer data](SkewFiveAXData.lean) gives 20 scaled doubly stochastic blocks with 68 shared triangles. The two coordinates of each point, the determinant factorization, the aggregate triangle weights, and the cancellations on 30 oriented edges are checked in Lean. Common barycentric interpolation follows [Grunspan's quadrilateral work](https://zenodo.org/records/25563853).

The proof takes limits from the strict ordered region, then exchanges the coordinates to cover both orders. The [audit](SkewFiveAXAudit.lean) records the full square, the chart and its inverse. The incremental verification rebuilt these four modules in a fresh output directory, using 158 source-hash-matched published imports. See [the reproduction instructions](README.md#reproduction). No priority or platform acceptance is claimed.
