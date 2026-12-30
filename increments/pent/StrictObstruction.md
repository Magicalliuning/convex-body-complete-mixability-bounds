# Excluding degenerate lists at a negative minimum

Liuning Peng (Magicalliuning) with OpenAI Codex assistance in the mathematical work, formalization and verification. December 2026.

## Result

Let P run over the compact convex subsets of the plane with interior and exactly five extreme points. A failure of complete mixability for normalized area at any count n ≥ 3 is equivalent to the existence of a count k in {3,4,5}, a strictly counterclockwise list p of five vertices with **area centroid zero**, and a continuous real function F on the plane satisfying all of the following conditions.

* Every zero-sum k-tuple in the plane has nonnegative total F.
* The integral of F over the pentagon of p is strictly negative.
* On every consecutive side a,b both reference-simplex integrals tri(F,a,a,b) and tri(F,a,b,b) vanish.

See [strict_iff and Obstruction.returns](QuadBridge.lean). All ten ordered triangle determinants of p are positive. The pentagon of p itself fails at k. The extremal choice can change the original shape.

## Why the limiting shape is strict

The [first variation with a centroid correction](Stationarity.md) gave the ten equalities conditional on the limit list being strict. Consecutive collinearities can be excluded without a separate description of every possible weakly convex list.

1. If the first three sites are collinear, deleting the middle site changes none of the signed integrals of continuous functions. This applies to area, to both first moments and to F. The area is positive.
2. Approximate the limiting list by strict lists, delete the same site in each list, then center each resulting quadrilateral. The signed integral is continuous through this operation at positive area. Consequently strict quadrilaterals would have negative centered integral for the same test. See [Erase.lean](Erase.lean).
3. The four remaining points have positive ordered determinants. [QuadFan.lean](QuadFan.lean) proves their two-triangle area formula, independence of the diagonals and intersection of the open diagonals. The earlier quadrilateral theorem gives the joint law. Integrating the zero-sum inequality gives the opposite sign. [QuadBridge.lean](QuadBridge.lean) verifies the centering and measure identities.
4. Rotation rules out every consecutive collinearity. With all ordered determinants nonnegative, strictness of the five consecutive ones forces strictness of the other five. The proof uses the affine parameter of an allegedly collinear triple.

## Consequence for finite tests

Choose any finite list of sites containing the vertices. Sites may coincide, and need not be confined to the pentagon. Write T(i,j,k) for the integral on the reference triangle mapped to the three sites. [TriSubdivision.lean](TriSubdivision.lean) treats collinear sites by continuity. [SimplexValues.lean](SimplexValues.lean) gives linear constraints on these real numbers for fixed site coordinates.

The constraints include symmetry, equality at repeated labels, signed triangle subdivision, division along collinear triples, the ten edge equalities, a negative weighted fan sum, and a nonnegative row sum for any three zero-sum columns. No row has to be discarded when its area is zero.

[StrictTables.lean](StrictTables.lean) shows that a failure gives one genuine failing shape and count for which **every** added finite site set admits such numbers. Ruling out the linear system for one site set per shape and short count would suffice. A feasible finite system alone gives no counterexample. The general pentagon question stays open here.

## Provenance and verification

The question is the pentagon restriction of [Wang's Open Problem 5](https://doi.org/10.1214/14-PS250). The quadrilateral step reuses the author's earlier [public Lean files at a fixed revision](https://github.com/Magicalliuning/math-research-supplements/tree/7321f2e5e1cc30a63c5a3e77cd8847db32f04a6c/increments/geom/src), including the proof following [Grunspan's work](https://zenodo.org/records/25563853). [QuadPriorThree](QuadPriorThree.lean) and [QuadPriorAll](QuadPriorAll.lean) adapt the imports of PlanarQuad and PlanarQuadAll. [QuadSupport](QuadSupport.lean) and [QuadMeasure](QuadMeasure.lean) contain the needed earlier interfaces. This reuse carries no new claim about the quadrilateral case.

See the [geometric audit](QuadBridgeAudit.lean), [table audit](StrictTablesAudit.lean), [checks](checks.txt) and [replay instructions](README.md#reproduction). The clean build in two stages covered 12 modules and 110 source-hash-matched published imports. The first six modules, including both quadrilateral dependencies, were built in an empty output directory. Their source hashes and compiled artifacts were checked before reuse in a second empty output directory for the remaining six. No priority or platform acceptance is claimed.
