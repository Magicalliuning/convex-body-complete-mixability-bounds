# Complete mixability for every convex pentagon with two parallel pairs

Liuning Peng (Magicalliuning), with OpenAI Codex assistance in mathematical research, certificate discovery, Lean formalization and verification. December 2026.

## Statement

Let a,b,c,d,e be the consecutive vertices of a convex pentagon P with interior. Suppose ab is parallel to de and ae is parallel to bc. For every integer n ≥ 3 there is a **single probability measure** on tuples (X₁,…,Xₙ) such that each coordinate has the normalized area law of P and their vector sum is n times its area centroid almost surely.

[paired_joint](CornerAll.lean) gives the explicit quantifiers. [original](CornerConclusion.lean) gives the [Left to Solve predicate](Statement.lean). Equivalently, this covers every invertible affine image of

    K(u,v) = conv{(0,0), (1,0), (1,u), (v,1), (0,1)},       0 < u,v < 1.

Both orientations are allowed. See unit_all and affine_all in [CornerConclusion](CornerConclusion.lean). The theorem requires neither equal cut ratios nor rational vertices. It is a partial result on [Wang's Open Problem 5](https://doi.org/10.1214/14-PS250). The [remaining equivalence](CornerConclusion.lean) leaves three, four and five copies on pentagons outside this class.

## The remaining region

Earlier proofs in this project covered [four copies](SkewFour.md), [five copies](PairedFive.md) and [three copies on the band and the complementary half-cut regions](SkewThreeWide.md). By coordinate exchange the only remaining case was three copies with

    1/2 < u < 1,      0 < v,      v(1+u) < u.

Write s = 1/u − 1 and t = 1/v − 2 − s. These conditions imply 0 < s < 1 and t > 0. Put r = t/(1+t), so the open unit square in (s,r) suffices. [CornerCover](CornerCover.lean) proves this coverage and gluing across any interior rectangular cuts by closedness of feasibility. [CornerTiles](CornerTiles.lean) verifies the coordinate identities on rational rectangles.

The successful certificate uses a **single open rectangle**, the whole square. Its positive variables are x=s/(1−s) and y=t. Thus

    u = (1+x)/(1+2x),     v = (1+x)/(2+3x+(1+x)y).

All scale denominators are positive there. The side u=1/2 and the band boundary v(1+u)=u are handled by the earlier three-copy theorem. The endpoints u=1 and v=0 are outside the five-extreme-point family.

## Four columns and a finite certificate

For clarity take unit scale. Put

    D = 1+u+v−uv,    f = (u+v²(1−u))/D,    g = (v+u²(1−v))/D.

Three times the area centroid is (1+f,1+g). [CornerBasis](CornerBasis.lean) checks the scaled identity and the following four three-entry columns, allowing all permutations.

    ( (0,0), (1,u), (f,1+g−u) )
    ( (1,0), (0,1), (f,g) )
    ( (1,0), (v,1), (f−v,g) )
    ( (1,u), (f,0), (0,1+g−u) )

Each column has that same vector sum. Three permuted columns placed side by side give three row triangles. The test in [OrbitCosts](OrbitCosts.lean) assigns each row the reference simplex integral of a separating price. A genuine failure would make the total of the three rows strictly positive in every arrangement.

[The packet](CornerAllData.lean) uses 106 arrangements and 92 triangle labels, including the flat triangles used to encode collinear subdivisions. For each arrangement j take a polynomial weight wⱼ in x,y with nonnegative integer coefficients. At least one weight is strictly positive throughout the open quadrant. Index triangles by k, write Δₖ for the signed doubled area in scaled coordinates, and let cₖ be a signed polynomial. The checks are

    Σⱼ (number of rows of type k in arrangement j) wⱼ = Δₖ cₖ,
    Σₖ cₖ ∂(triangle k) = A ∂(pentagon),      A ≥ 0.

The second equality holds coefficient by coefficient on oriented edges. No division by a row determinant is used. The same equations therefore handle flat triangles. They can insert the subdivisions without contributing any positive row mass.

By the signed triangle identity, summing the price inequalities with these weights now gives A times the integral on the pentagon. The left side would be strictly positive and the right side nonpositive. This contradiction proves three-copy mixability. The [earlier all-count equivalence](SkewFiveGlobal.lean) then proves the statement.

## Reproduction

The checker is split into [shape and determinant evaluation](CornerChart.lean), [boundary balance](CornerBoundary.lean), [nonnegative combination soundness](CornerFarkas.lean), [signs and permutations](CornerAllBase.lean), [row weights](CornerAllAmounts.lean), and [oriented edge identities](CornerAllEdges.lean). The search used numerical linear algebra to suggest a support, then rational elimination and integer verification. The formal proof only imports Lean declarations and uses kernel-checked arithmetic.

Run `bash verify.sh paired.modules` in the [documented environment](README.md#reproduction) to replay the dependency list. See the [checker audit](CornerTilesAudit.lean), [end-to-end audit](CornerConclusionAudit.lean) and [checks](checks.txt). The replay list has 312 modules. In the incremental check, 288 already published imports were matched by source hash and the 24 new modules were built in isolated output directories, with verified prefixes reused. The 92 weight checks are split across CornerRows0 through CornerRows9 to bound kernel memory. All checks use the exact same coefficient packet.

## Context

For earlier results on quadrilaterals see [Grunspan, version 2](https://zenodo.org/records/25563853). The separation between a reusable nonnegative combination checker, a parameter cover, and explicit data was inspired by [jleguina's proof of A315907](https://github.com/lefttosolve2/open-math-agents/blob/b50de886f4a29458aff1e64e9a6e8232d35e28b6/proofs/oeis-a315907.lean#L134-L154). The geometric identities, parameters and packet here concern the pentagon problem. The earlier polynomial and coupling library is from this project, with AI assistance acknowledged in the repository. No priority or platform acceptance is claimed.
