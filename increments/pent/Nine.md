# Nine or more copies for a class of laws on every convex pentagon

Liuning Peng (Magicalliuning), with OpenAI Codex assistance in mathematical research, formalization and verification. December 2026.

## Statement

Let P be a compact convex subset of the plane with nonempty interior and exactly five extreme points. Write U for normalized area on P, and g for its centroid. Let n ≥ 9 be an integer. Let ν be any probability law supported on P, with mean g, satisfying the inequality of measures

    ν ≥ (35/(4n)) U.

Then a single coupling of n copies of ν exists with almost surely constant sum ng. See [`robust_joint`](PentNine.lean). At n = 9 this allows, for example, 35/36 of U plus 1/36 of any probability law on P with mean g. The added law can have atoms.

The uniform specialization [`from_nine`](PentNine.lean) returns the exact Left to Solve predicate. The [expanded statement](PentNine.lean) gives the sum and all marginals under one probability measure. The argument uses no symmetry or parallelism of P. The short counts 3, 4 and 5 for arbitrary pentagons remain open here.

## A geometric area margin

Center P at g. If the desired joint law fails to exist, [compact duality](NineDual.lean) and [affine normalization](NineDeficit.lean) give a continuous nonnegative cost F and M > 0 with three zeros a,b,c in P and nonnegative weights u,v,w summing to one such that ua+vb+wc = 0. The zeros may repeat. Every tuple summing to zero has total cost at least M. The measure inequality gives

    (35/4) ∫_P F < M |P|.

Take i,j,k copies of a,b,c respectively and leave m entries, where 2 ≤ m ≤ 4. Write (m/2)s = −ia−jb−kc and D(s) = P ∩ (s−P). Integrating the remaining entries in this centrally symmetric region, as in the [even](Twelve.md) and [odd](Eleven.md) reserve arguments, forces

    (35/4) |D(s)| < m |P|.

See [NineCharge.lean](NineCharge.lean). The main geometric statement [`reserve_exists`](NineGeometry.lean) shows that some such choice must violate the strict inequality. It applies to contact sets without specifying a marginal law. The [offset area estimate](Offset.md) forbids s in tP whenever 1/2 ≤ t ≤ 2 and 9m ≤ 2(35/4)(2−t)².

| m | t | (m/2)t |
|---|---|---|
| 2 | 197/200 | 197/200 |
| 3 | 227/300 | 227/200 |
| 4 | 113/200 | 113/100 |

## Rounding and three excluded points

Put Q = n−2−87/100. Take the floors of Qu, Qv, Qw. If they total at least n−4, reduce counts as needed to leave four entries. The residual weights sum to 113/100, giving a forbidden s for m = 4.

Otherwise the floors total n−5. Add one to each, giving three positive counts i,j,k of sum n−2. Increase Q until one target weight meets its count. After a cyclic permutation, write

    i = lu+(197/200)p,    j = lv+(197/200)q,    k = lw,
    p,q ≥ 0,    h = p+q ≤ 174/197 < 177/200.

[NineRound.lean](NineRound.lean) permits zero weights and ties. For m = 2 keep all three counts. For m = 3 decrease j or i by one. The corresponding three points that must be outside P are

    −pa−qb,
    (−pa+(200/197−q)b)/(227/197),
    ((200/197−p)a−qb)/(227/197).

Since −x/2 lies in P for all x in P by [`mate`](CentroidChord.lean), the first exclusion implies h > 1/2.

## A first-moment contradiction

Use coordinates (x,y) for x(a−b)+yb. Let I(y) be the x-section and W(y) its length. Thus a = (1,1) and b = (0,1). The last two exclusions imply I(0) is contained in the open interval (−L,R), where

    L = p/(h+27/197),    R = q/(h+27/197),    L+R ≤ 13/15.

In particular the two coordinate vectors must be independent, since otherwise I(0) would contain points a unit apart or be unbounded. The segments [a,b] and [−a/2,−b/2] show that W(y) ≥ (2+y)/3 for 0 ≤ y ≤ 1, and that I(0) contains [−1/3,1/3]. Hence L and R are both at most 8/15.

Joining any point x in I(−t) for t ≥ 0 to a and to b yields

    −(1+t)L < x < (1+t)R−t.

Thus W(−t) ≤ 13/15−2t/15 wherever positive. For t ≥ 177/200, blend I(−t) with [−1/2,0] at height −1/2 until reaching height −h. The resulting interval must lie entirely on one side of −p. Using (53/20)(h−1/2) ≤ h+27/197, this gives the stronger bound

    W(−t) ≤ (8/15)(93/40−33t/20) = 31/25−22t/25

on the remaining positive support, which ends by 31/22. [NineSlice.lean](NineSlice.lean) and [NineTail.lean](NineTail.lean) prove these inequalities.

The positive first moment is at least ∫₀¹ y(2+y)/3 dy = 4/9. On the other side the absolute first moment is at most

    ∫₀^(177/200) t(13/15−2t/15) dt + ∫_(177/200)^(31/22) t(31/25−22t/25) dt
    = 3962695967/9075000000 < 4/9.

Both must agree because the origin is the area centroid. [NineMoment.lean](NineMoment.lean) checks the integrals and the contradiction.

## Scope and reproduction

The proof uses the earlier contact and offset results in this project and the symmetric integral test extracted from [Open Math Agents #386539](https://github.com/lefttosolve2/open-math-agents/pull/386539). The compact duality and support estimates adapt the author's previous work in [PentagonDual](lib/PentagonDual.lean) and [FreeVertices](https://github.com/Magicalliuning/math-research-supplements/blob/c3931963153d9ef65f5baed6590401e48ba90c05/increments/geom/src/FreeVertices.lean). For background, [Shmalo](https://github.com/yspennstate/complete-mixability-large-n) studies a uniform component on a real interval. The [high-dimensional result of Fang and Wu](https://github.com/kian-2026/Mixability-in-vector-spaces) treats uniform convex-body laws. A parallel project by the same author studies the nine-copy uniform statement on general planar bodies via relative chord length. Here the additional conclusion is the quantitative nonuniform result above, proved by the first-moment argument. No priority or independent platform acceptance is claimed.

See [the audit](PentNineAudit.lean) and [replay instructions](README.md#reproduction). The increment was compiled in a fresh directory with 94 previously checked public imports matched by source digest.

For this proof alone, run the following command from the pinned Mathlib checkout with PENT set to the absolute path of this directory. The [manifest](nine.modules) includes the complete 105-module dependency closure.

```sh
lake env bash "$PENT/verify.sh" nine.modules
```
