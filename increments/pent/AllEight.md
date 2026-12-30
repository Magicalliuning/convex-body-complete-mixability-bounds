# All counts from eight for every convex pentagon

Liuning Peng (Magicalliuning) with OpenAI Codex assistance in mathematical research, formalization and checking. December 2026.

## Theorem

Let P be a compact convex set in the plane with interior and exactly five extreme points. Let U be its normalized area measure and g its area centroid. For every integer **n ≥ 8**, there is one probability measure on n-tuples whose marginals all equal U and whose vector sum equals ng almost surely.

More generally, one can replace U by a probability measure ν with full mass on P, mean g, and ν ≥ (8/n) U as measures. In particular (1−t)U+tρ works whenever 0 ≤ t ≤ 1−8/n and ρ is a probability law on P with mean g. The 1/9 example at nine copies permits atoms.

See [`from_eight`, `joint_eight`, `robust_joint` and `mixture`](PentOct.lean). This lowers the [previous uniform threshold of nine](Nine.md) and enlarges the class of nonuniform laws. The reduction to three, four and five copies still leaves the general all-count question open.

## From contacts to reflection area

Center all coordinates at g. Write D(s) = P ∩ (s−P). As in the earlier compact duality and contact argument, failure forces a nonnegative continuous cost F and M > 0 with

    8 ∫_P F < M |P|,       Σ F(xᵢ) ≥ M whenever xᵢ ∈ P and Σ xᵢ = 0.

Three zeros a,b,c of F have nonnegative barycentric weights u,v,w with sum one and ua+vb+wc=0. Repeated zeros and zero weights are allowed. For nonnegative integers i,j,k and r in {2,3,4} with i+j+k+r=n and

    ia+jb+kc + (r/2)s = 0,

one must have 8 |D(s)| < r |P|. Indeed the other r entries can be coupled inside this centrally symmetric region with the specified sum. Integrating their cost gives the strict bound. The respective files are [OctDeficit](OctDeficit.lean), [OctCharge](OctCharge.lean) and [the odd reserve](PentOddReserve.lean).

Round down (n−3) times each barycentric weight. If the floors sum to at least n−4, reduce the counts to leave four entries. The remaining displacement is in P, so the [half-area bound](Offset.md) contradicts the strict bound. Otherwise add one to each floor. These three positive counts total n−2. Increase the common multiplier until a count is attained, taken to be the last after cyclic permutation. In [OctRound](OctRound.lean) the excesses on a,b are nonnegative P₁,P₂ with h = P₁+P₂ ≤ 1.

## The two sums

Use coordinates x(a−b)+yb, so a=(1,1) and b=(0,1). The two-entry and three-entry bounds, with the [offset estimate](OffsetLens.lean), exclude the following points from P.

    (−P₁, −h) / 0.939,    (−P₁, 1−h) / 1.05,    (1−P₁, 1−h) / 1.05.

The [coordinate argument](OctShape.lean) proves that this frame is nondegenerate, that h > 0.939/2 and that the central section [−L,R] satisfies

    L,R ≥ 1/3,       (h+0.05)L ≤ P₁,       (h+0.05)R ≤ P₂.

Write W=L+R, B=(1+2h)/3 and d=1−B. Then 2/3 ≤ W ≤ 20/21 and 3/5 ≤ B ≤ 1. Dropping one of the first two contacts leaves three entries and the sum parameter (s,d), where s is either −2P₁/3 or 2(1−P₁)/3. Pick the nearer value to R−L+(1+L−R)d/2. Its distance is at most 1/3−δ with

    δ = max(0, (13/20)|R−L| − (1−21W/20)/3).

[OctChoice](OctChoice.lean) checks this gain from the asymmetry of the central chord. The code uses p=P₁/0.939 and q=P₂/0.939.

## Section comparison

The interval J(y) = [−L+Ly, R+(1−R)y] is inside the section at y for 0 ≤ y ≤ 1. For y ≤ 0 it contains that section. At −B ≤ y ≤ d/2, intersect with the reflection of the section at d−y. At most one end of J(y) is lost, of length at most

    1/3−δ−(1−W)(d/2−y).

On negative heights apply this loss to the actual section. On nonnegative heights apply it to J(y). Put f(t) equal to the section length at −t, G its integral on [0,∞) and H its integral on [0,B]. Doubling the integral up to d/2 gives the following lower bound on the overlap in the new coordinates.

    2H + (1/3−W)(2B−1) + (1−W)(1−B)²/2 + (1+B)δ.

See [OctClip](OctClip.lean) and [OctIntegral](OctIntegral.lean).

## Two estimates for H

Write A for the area of P in these coordinates. [The one-dimensional centroid argument](OctBalance.lean) gives G ≥ 4A/9 and G ≥ 4W/5.

* If G ≤ 61W/60, compare f with the descending straight line starting at W and enclosing area G before reaching zero. [Single crossing](OctSide.lean) gives H ≥ WB−W²B²/(4G).
* If G ≥ 61W/60, the excluded negative point bounds the tail. With U₀=max(L,R), at t ≥ B+1/15 the width f(t), whenever positive, is at most U₀(1.011−0.979(t−B)). This follows by interpolation to height −h/0.939 using the chord [−1/2,0] at height −1/2. On [B,B+2/15] pair heights about B+1/15. Concavity controls the sum where both sections have positive width. If one is zero, the bound (19/20)W suffices. [OctTail](OctTail.lean) and [OctSpill](OctSpill.lean) give G−H ≤ 0.523 U₀+1/3000.

In both cases [the rational inequalities](OctAlgebra.lean) give overlap at least 27G/32 ≥ 3A/8. This contradicts the three-entry bound. [OctGeometry](OctGeometry.lean) completes the case split. All terminating decimals here denote exact rational constants.

## Verification and attribution

Run `bash verify.sh oct.modules` in the [documented environment](README.md#reproduction) to replay the 112-module dependency list. See [the signature and axiom audit](PentOctAudit.lean). The incremental verification rebuilt 16 modules with 96 published imports matched by source hash.

This is a partial result on [Wang's Open Problem 5](https://arxiv.org/abs/1411.6190). It builds on the author's earlier contact and centrally symmetric coupling arguments, including [the merged symmetric-body proof](https://github.com/lefttosolve2/open-math-agents/pull/386539). It makes no claim of priority or platform acceptance.
