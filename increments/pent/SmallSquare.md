# Five copies on a closed square of small cut parameters

Liuning Peng (Magicalliuning), with AI assistance in the earlier certificate construction and OpenAI Codex assistance in completing and checking the formal proof. December 2026.

Let K(u,v) be the convex hull of (0,0), (1,0), (1,u), (v,1) and (0,1). For **every 1/5 ≤ u,v ≤ 1/4**, [`five_vstar`](SkewFiveVStar.lean) proves five-copy complete mixability of its normalized area law. These parameters lie below the earlier sufficient cutoff of 7/27 for the larger parameter in [the three-region argument](Eight.md).

The two independent coordinates for the interior are

    u = (4+5x)/(20(1+x)),     v = (4+5y)/(20(1+y)),     x,y > 0.

The [integer arrays](SkewFiveVStarData.lean) specify 21 scaled doubly stochastic blocks at five copies. They use 43 shared triangles. The coordinate proof verifies the column sums against five times the area centroid and checks that the marked entries belong to the polygon. Lean checks the polynomial identities, nonnegative weights, row and column balances, signed areas and internal edge cancellations. The [shared-triangle theorem](BirkhoffShared.lean) applies in the interior. Approaching each boundary point from the direction of (9/40,9/40) includes all four edges and their endpoints by [closedness](SkewOutCore.lean).

The construction follows common barycentric interpolation as in [Grunspan's quadrilateral work](https://zenodo.org/records/25563853). See the [signature and axiom checks](SkewFiveVStarAudit.lean) and [reproduction instructions](README.md#reproduction). The three modules were rebuilt in an isolated output directory against source-hash-matched published dependencies. The general pentagon problem remains open here. No priority or platform acceptance is claimed.
