# A vertex neighborhood with one radius for all copy counts

Liuning Peng (Magicalliuning), with OpenAI Codex assistance in exploration, proof design, Lean formalization and checking. See [the project notes](README.md) for dependencies, acknowledgments and reproduction.

## Statement

Let p₀ be the ordered vector of five points (0,2), (−4,1), (0,0), (3,0), (2,1). There exists ε > 0 such that for every ordered vector p of five planar points with

    maxᵢ ‖pᵢ − (p₀)ᵢ‖₂ < ε,

the hull K(p) is a compact convex set with nonempty interior and precisely five extreme points, and for every integer n ≥ 3 there is a probability measure on n planar points with all marginals equal to normalized area on K(p) and almost surely constant sum. The sum is n times the area centroid of K(p).

This is [Local.open_family](OpenFamily.lean) in the original Left to Solve predicate. The metric in Lean is the product sup metric on five copies of the Euclidean plane. All ten real coordinates can vary. This first proof gives no numerical radius. See [the quantitative extension](Explicit.md) for an explicit bound. The result concerns vertex perturbations of pentagons. It does not assert stability under general perturbations of the measure or of the number of extreme points.

## From tables to strict linear inequalities

The common-simplex construction follows the method of [Grunspan v2](https://zenodo.org/records/25563853). A table has three columns. Each column consists of n points in K(p) and sums to ng, where g is the area centroid. Interpolating the columns with common barycentric coordinates preserves the sum. For a continuous dual test, each table therefore has a nonnegative sum of row averages. The [edge criterion](lib/PentagonCriterion.lean) represents each row by the oriented circulation of an edge function divided by the signed doubled area of the triangle. The integral to be bounded is proportional to the circulation around the pentagon.

Write A,B,C,D,X for the vertices. The following columns and their permutations suffice near p₀. Letters U,V,W in each row of the chart refer only to that row. Choose each auxiliary point to make the corresponding column sum equal to ng.

| Copies | Columns | Tables | Free edge values | Reference vertex | Two cleared edges |
|---|---|---:|---:|---|---|
| 3 | ACU, BDV, BXW | 13 | 13 | B | AD, CD |
| 4 | ACUU, BDXV | 10 | 10 | B | AD, CD |
| 5 | ACXUU, ABCDV | 10 | 10 | A | BC, CD |

[Gauge.lean](Gauge.lean) first replaces an antisymmetric edge value F(i,j) by its circulation around the triangle from the reference vertex to i to j. This leaves all circulations unchanged and clears edges incident to the reference vertex. The second adjustment adds the edge integral of an affine function vanishing at g, normalized so that the two edges in the chart also have value zero. The required interpolation uses the two triangle centroids and g. Noncollinearity holds at p₀ and persists nearby. This adjustment leaves both the total for each table and the integral over the pentagon unchanged.

For the remaining variables z, consider all inequalities saying that the chosen table totals are nonnegative and that the boundary circulation is **nonpositive**. At p₀ these simultaneous homogeneous inequalities force z = 0. The Lean proofs check the rational coefficients by linear arithmetic. The three-copy tables here differ from the [first certificate](ThreeExample.lean). They require no edge subdivision at a moving collinear point.

## Why the neighborhood exists

If a nonzero solution existed, scaling by the reciprocal norm would give one on the unit sphere. Every sphere point strictly violates at least one inequality at p₀. The row determinants are nonzero there, so that failure persists in a neighborhood of the parameter and the sphere point. Compactness of the sphere gives a single neighborhood excluding all normalized solutions. See [Strict.lean](Strict.lean).

[Patch.lean](Patch.lean) proves continuity of the centroid at p₀ and persistence of strict vertex order. Each moving auxiliary point lies strictly in a triangle of vertices at p₀. Thus the column sums, membership, signs and cleared-edge conditions all work together nearby. If the integral were negative, the normalized edge vector would belong to the cone, hence be zero, contradicting negative boundary circulation. Intersecting three neighborhoods and adding copy counts proves the claim.

| Copies | Homogeneous inequalities | Nodes and membership | Geometric application |
|---|---|---|---|
| 3 | [Cone3](Cone3.lean) | [Nodes3](Nodes3.lean) | [Join3](Join3.lean) |
| 4 | [Cone4](Cone4.lean) | [Nodes4](Nodes4.lean) | [Join4](Join4.lean) |
| 5 | [Cone5](Cone5.lean) | [Nodes5](Nodes5.lean) | [Join5](Join5.lean) |

These fixed tables were selected by numerical experimentation. The formal proof depends only on the displayed Lean sources and Mathlib. The final [residual equivalence](OpenFamily.lean) retains all shapes outside the neighborhood except where the earlier geometric criteria already apply. A failed table search does not disprove complete mixability.
