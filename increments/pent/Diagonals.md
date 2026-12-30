# Two crossing diagonals and three columns

Liuning Peng (Magicalliuning), with OpenAI Codex assistance in mathematical research, formalization and checking. December 2026.

## Geometry

Let a,b,c,d,e be the consecutive vertices of a compact convex pentagon P in counterclockwise order. Write [abc] for the oriented doubled area, T for the doubled area of P and g for its area centroid. For the diagonal ac the only possible third point of a balanced triple is r = 3g − a − c.

[DiagonalPrice](DiagonalPrice.lean) proves that the four side determinants at ab, bc, cd, ea are strictly positive at r and that

    T [der] = [abc] [bde] − [ade] [cde].

Thus r lies in P precisely when the right side is nonnegative. Equality places r on de. Call the diagonal safe when the right side is strictly positive.

**There is a cyclic labeling for which both ac and bd are safe.** In particular there are two triples with sum 3g whose first two sites cover four different vertices and whose third sites are strictly inside P. See [two_diagonals](TwoDiagonals.lean).

Here is the selection argument. Put x=[abe], y=[abc], z=[bcd], u=[cde], v=[ade], t=[bde], h=[abd], k=[bce]. Then

    h = t+x−v,      k = t+z−u,      hk = xz+yt.

The last identity is a Plücker relation. As yt is positive, either v<t or u<t. In the first case, if u≤y then vu<yt and ac is safe. Otherwise h>x and uh>yx, so ce is safe. In the second case, if v≤y then vu<yt. Otherwise k>z and vk>yz, so da is safe. Rotate this conclusion to obtain five disjunctions. At least two consecutive rotations of ac are safe. This proves the claim without selecting a maximum-area triangle.

## A finite sufficient test

Use the selected ordering. At n=3 take the two triples above and complete e by one of the [ten boundary-pair choices](FiniteRim.md). For n=4 or 5 let m=n−2. To complete a,c, use the boundary codes for m points of average

    (1−1/m)g + r/m.

This is in P by convexity. Complete b,d in the same way. The last vertex e receives n−1 boundary points of average (ng−e)/(n−1). [DiagonalArrays](DiagonalArrays.lean) and [DiagonalCriterion](DiagonalCriterion.lean) show there is always at least one valid code combination. The following counts include repeated and rejected codes.

| n | Sites at most | Choices for each diagonal | Choices for e | Code combinations |
|---|---|---|---|---|
| 3 | 9 | 1 | 10 | 10 |
| 4 | 12 | 10 | 200 | 20,000 |
| 5 | 15 | 200 | 4,000 | 160,000,000 |

[ThreeColumns](ThreeColumns.lean) restricts the signed edge prices to these three columns. Choose an allowed pair of pins. Test every multiset of three columns, including repetitions, and independently permute the second and third. For nonflat rows impose the sum of the signed triangle ratios as in the [previous test](Inscribed.md). There are at most 10(n!)² row arrangements per choice of columns.

A single infeasible system proves the original complete mixability predicate for that shape and count. Any actual failure requires feasibility for every valid choice of those codes and pins. The all-count result would follow from success of all three short tests on every selected list. This remaining condition is open. Feasibility by itself does not refute mixability.

## Verification

This is a restriction of [Wang's question](https://doi.org/10.1214/14-PS250). For earlier work on balanced triples for quadrilaterals see [Grunspan, version 2](https://zenodo.org/records/25563853). See the [signature and axiom audit](DiagonalCriterionAudit.lean) and [reproduction instructions](README.md#reproduction). Six modules were compiled in an empty output directory with 99 published imports checked by source hash. No priority or platform acceptance is claimed.
