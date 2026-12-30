# Stationarity and ten side conditions

Liuning Peng (Magicalliuning) with OpenAI Codex assistance in the mathematical work, formalization and verification. December 2026.

## Exact reduction

Use the [centered vertex lists and signed fan integral](Extremum.md). [`critical_iff`](StationaryEdges.lean) proves that a failure of the full pentagon assertion is equivalent to the existence of the following data.

* A count n in {3,4,5} and a continuous function F on the plane with nonnegative total cost on every zero-sum n-tuple.
* A limit p of centered counterclockwise five-vertex lists. Its signed area is strictly positive and its signed integral of F is strictly negative.
* For every velocity v for which p+tv stays in the closure of the ordered lists for all sufficiently small t of either sign, the first variation of the **raw** integral of F vanishes.
* If p has all ten ordered determinants positive, then for every consecutive pair a,b of its vertices,

      tri(F,a,a,b) = tri(F,a,b,b) = 0.

Here tri averages using the ordinary integral on the reference simplex {(s,t) | s,t ≥ 0, s+t ≤ 1}. It has a well-defined value when a vertex is repeated. These two equations per side are additional constraints on the global separator.

[`Critical.returns`](StationaryEdges.lean) gives an actual failing pentagon of the same count in every neighborhood of the centered limit. The limit need not be assumed to have five distinct vertices in this reduction. Only the last bullet is conditional on strictness.

## Why the correction works

The minimum in [the preceding reduction](GlobalMinimum.lean) uses recentered shapes. When perturbing a polygon one must therefore also perturb its centroid.

[CenterList.lean](CenterList.lean) proves the two centered first-moment equations on the full closure. Negative score rules out zero area. [CenterMotion.lean](CenterMotion.lean) computes the exact shift to the centroid at finite t using the changes of the coordinate integrals and the perturbed area. Continuity of the first-order coefficient and minimality for both signs of t force that coefficient to vanish for the recentered motion.

Write A for the area, D(F,v) for the first variation from [AreaFlux.lean](AreaFlux.lean) and wᵢ for translating all five vertices by coordinate vector i. [CenterPrice.lean](CenterPrice.lean) replaces the original test f by

    F(x) = f(x) − Σᵢ D(f,wᵢ) xᵢ / A.

The correction preserves the cost on zero-sum tuples and the signed integral on the centered list. Its first variation cancels the entire contribution from recentering, leaving D(F,v)=0 without recentering the motion.

For a strict list, move the initial vertex of a side parallel to the preceding edge. Only one nonzero determinant coefficient remains in the first variation. Move the other vertex parallel to the following edge to obtain the second equality. [StationaryEdges.lean](StationaryEdges.lean) rotates these two calculations around all five sides.

## Context and verification

The target is the pentagon case of [Wang's question](https://arxiv.org/abs/1411.6190). For sliding and tilting sides in another polygonal variational problem see [Bonacini, Cristoferi and Topaloglu](https://doi.org/10.1007/s12220-021-00737-7). The proof here uses signed simplex integration with a centroid constraint.

See [the audit](StationaryEdgesAudit.lean) and [build instructions](README.md#reproduction). Five new modules were rebuilt in an empty output directory against 106 source-hash-matched published imports. Ruling out the stationary certificates is open. No priority or platform acceptance is claimed.
