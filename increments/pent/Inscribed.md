# Five boundary columns for arbitrary convex pentagons

Liuning Peng (Magicalliuning), with OpenAI Codex assistance in mathematical research, formalization and verification. December 2026.

## The construction

Let P be a compact convex pentagon with interior and exactly five extreme points. Write g for its area centroid. For n ≥ 3 one can take five columns of n points on the boundary of P, one anchored at each vertex, with each column summing to ng. For n = 3 this gives a family of triples of the kind discussed in the concluding paragraph of [Grunspan's quadrilateral paper, version 2](https://zenodo.org/records/25563853). Existence of such columns is one step toward a coupling. The row inequalities below still have to be handled.

1. [RimPair.lean](RimPair.lean) proves that every point q in a compact convex planar set is the midpoint of two frontier points. If q lies on the frontier, repeat it. Otherwise translate q to zero. The gauge in direction v and the gauge in direction −v agree somewhere along a nonvanishing arc from v₀ to −v₀, by the intermediate value theorem. Rescale the corresponding vectors to the frontier.
2. [RimWords.lean](RimWords.lean) constructs any m ≥ 2 boundary entries with average q. Given boundary points x,z with sum 2q, use x as one entry. For m > 2 the new average of the remaining m−1 entries is a convex combination of q and z.
3. Given a prescribed first entry a in P, the other n−1 points must average (ng−a)/(n−1). This is a convex combination of g and the point (3g−a)/2, which belongs to P by [the centroid inclusion](CentroidChord.lean). Apply the previous step. When the prescribed entry is a vertex, it too is on the boundary.

## What must be checked

Take any such array X indexed by a column in {0,…,4} and a row in {0,…,n−1}. There are at most 5n labels. Designate one occurrence of each vertex. Use the two independent pins of [Force.lean](Force.lean), which exist for every pentagon. An unknown antisymmetric real array G on ordered pairs of labels must have the following properties.

* It vanishes on every pair starting at vertex 0 and on the two pinned edges out of vertex 1.
* Its sum along the oriented pentagon is −1. Identical points carry identical values. The circulation on every collinear triple is zero.
* Choose any three columns in nondecreasing order with repetition. Permute the last two independently. Whenever all n rows have nonzero determinants, the sum over rows of the circulation divided by the signed doubled triangle area is nonnegative.

For fixed sites and pins these are finite linear constraints. The maximum number of row arrangements is 35(n!)² before removing flat rows or duplicates.

[Theorem `forced`](RimCriterion.lean) says that an actual failure at n yields a feasible G for **every** such choice of columns and pins. Thus in order to prove mixability, one infeasible choice suffices. [`all_three_tests`](RimCriterion.lean) combines these tests at n = 3, 4 and 5 to cover every n ≥ 3. [`failure`](RimCriterion.lean) returns a short failing count on the same pentagon and proves that its column choices and pins exist. A feasible array alone gives no counterexample. No universal infeasibility claim is made here.

The [earlier finite test](Finite.md) permits four arbitrary columns together with additional words over their labels. This version builds five columns tied to the actual vertices, restricts the auxiliary sites to the boundary, and only tests permutations of the selected columns. The two sufficient conditions are not asserted to be equivalent.

## Verification

See the [axiom and signature checks](RimCriterionAudit.lean) and [reproduction instructions](README.md#reproduction). The construction uses the project's compact duality and signed triangle integration, with gauge normalization following the author's earlier work. No priority or platform acceptance is claimed.
