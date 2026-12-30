# Five copies on the upper square of cut parameters

Liuning Peng (Magicalliuning), with AI assistance in the earlier certificate construction and OpenAI Codex assistance in completing and checking the formal proof. December 2026.

Write K(u,v) for the convex hull of (0,0), (1,0), (1,u), (v,1) and (0,1). For **every 1/2 ≤ u < 1 and 1/2 ≤ v < 1**, [`five_upper_square`](SkewFiveA2Half.lean) proves complete mixability of the normalized area measure of K(u,v) at five copies. This covers arbitrarily shallow unequal cuts of a corner. It complements the [previous three ranges](Eight.md).

After exchanging the coordinates when necessary let v ≤ u. Put D = 1+u+v−uv and S = 5(1+(u+v²(1−u))/D)/3, five times the first coordinate of the area centroid. The proof uses 2+v/2 < S < 5/2. The interior chart is given by

    v = (1+2y)/(2(1+y)),     S = (2+v/2+5x/2)/(1+x),     x,y > 0.

The inverse uses y = (2v−1)/(2(1−v)) and x = (S−2−v/2)/(5/2−S). Injectivity of the first centroid coordinate at fixed v recovers u. Closure and coordinate exchange include both lower endpoints.

The [integer certificate](SkewFiveA2HalfData.lean) has 17 doubly stochastic blocks up to scale and 49 shared triangles. The proof connects their polynomial identities to the [shared-triangle theorem](BirkhoffShared.lean), then to the upstream joint probability law with all five area marginals. It uses common barycentric interpolation following [Grunspan's quadrilateral work](https://zenodo.org/records/25563853). Integer identities are checked in the Lean kernel.

See the [signature and axiom checks](SkewFiveA2HalfAudit.lean) and [reproduction instructions](README.md#reproduction). The new modules were checked in an empty output directory with source-hash-matched published imports. This result leaves other pentagon shapes open. No priority or platform acceptance is claimed.
