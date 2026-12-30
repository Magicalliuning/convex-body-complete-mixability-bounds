# Global tests and extremal centered shapes

Liuning Peng (Magicalliuning) with OpenAI Codex assistance in the mathematical research, formalization and checks. December 2026.

## Equivalence

Fix n in {3,4,5}. Call a continuous real function F on the plane a global test when the sum of its values on **every** zero-sum n-tuple in the plane is nonnegative. For a pentagon P with area centroid g the relevant integral is

    I(P,F) = ∫ over P of F(x−g) dx.

[GlobalFloor.lean](GlobalFloor.lean) proves that failure at n on P is equivalent to I(P,F) < 0 for a global test that is Lipschitz and satisfies F(y) ≥ ‖y‖−M for some finite M. The forward implication extends a strictly separating cost f from P by taking the minimum over a in P of

    f(a) + K ‖a−g−y‖.

Choosing K ≥ 1 sufficiently large makes the sum constraint hold throughout the plane by the compact penalty argument of [PairPenalty.lean](PairPenalty.lean). The reverse implication integrates the tuple inequality against the alleged joint law.

[GlobalMinimum.lean](GlobalMinimum.lean) strengthens the choice of shape. Given any failure, for one short count there is a **single** such F for which the signed fan integral attains a negative minimum over the closure of all centered, counterclockwise, strictly convex five-vertex lists. The signed fan integral is the sum over the three fan triangles of the determinant times the integral on the reference simplex. It agrees with I on actual centered pentagons and remains continuous on limiting lists.

Conversely, [`Worst.returns`](GlobalMinimum.lean) gives a true pentagon with nonempty interior and five extreme points failing at that count in every open neighborhood of the minimizing centered list. The limit itself may have redundant points. The theorem `worst_iff` expresses both directions for the original all-count claim. Finding such an extremum or ruling it out remains open.

## Compactness and a first variation

[GlobalBound.lean](GlobalBound.lean) proves that every negative competitor satisfies ‖z−g‖ < 9M for every z in P. Indeed (P+z)/2 is contained in P and has one quarter of its area. Integrate the triangle inequality for z−g using the midpoint (x+z)/2. It follows that ‖z−g‖ is at most nine times the mean distance from g. Linear growth and negativity bound this mean by M. This gives a compact truncation without assuming a bound on the original shape parameters.

[AreaFlux.lean](AreaFlux.lean) computes the exact increment of the signed integral for a vertex motion p ↦ p+tv. In the first variation each oriented edge from a to b with endpoint velocities u,v contributes

    det(u,b−a) tri(F,a,a,b) + det(v,b−a) tri(F,a,b,b).

Here tri integrates F in simplex coordinates, so a repeated vertex is meaningful. The file proves an identity for arbitrary finite t and continuity of the coefficient at t=0. This is the variation of the raw integral. Applying it to the centered minimum also requires accounting for the motion of the centroid.

The problem is the pentagon specialization of [Wang's question](https://arxiv.org/abs/1411.6190). For related variations of polygon edges in a different optimization problem see [Bonacini, Cristoferi and Topaloglu](https://doi.org/10.1007/s12220-021-00737-7). The proof here uses the earlier compact duality and signed triangle computations of this repository.

See the [minimum audit](GlobalMinimumAudit.lean), [area variation audit](AreaFluxAudit.lean) and [reproduction instructions](README.md#reproduction). Six new modules were rebuilt against 102 source-hash-matched public imports in an isolated output directory. No priority or platform acceptance is claimed.
