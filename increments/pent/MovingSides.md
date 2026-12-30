# Moving the sides of one fixed pentagon

Liuning Peng (Magicalliuning), with OpenAI Codex assistance in mathematical research, formalization and checking. December 2026.

## An equivalent condition

Given a compact convex pentagon P with interior and exactly five extreme points, let g be its area centroid and shift its vertices by −g. Denote the centered body by K and its counterclockwise vertices by pᵢ. Fix **one** positive integer n.

The following condition is equivalent to n-complete mixability of normalized area on P.

Take a probability law of a zero-sum tuple of n points of K. Choose a nonnegative scalar a and a real linear map M on the plane. The only marginal identity required is the following pooled one, for every continuous real test F on the plane.

    E Σⱼ F(Xⱼ) = a ∫_K F(x) dx + Σᵢ (uᵢ tri(F,pᵢ,pᵢ,pᵢ₊₁) + vᵢ tri(F,pᵢ,pᵢ₊₁,pᵢ₊₁)),
    uᵢ = det(Mpᵢ, pᵢ₊₁−pᵢ),   vᵢ = det(Mpᵢ₊₁, pᵢ₊₁−pᵢ).

Indices wrap around. The determinant here is the ordinary two-vector determinant. The integral tri uses Lebesgue measure on the reference triangle {(s,t) | s,t ≥ 0, s+t ≤ 1}, of total mass 1/2. Thus the two repeated-vertex terms on a side give its endpoint weights. In the parameter z from 0 to 1 the combined density is (1−z)uᵢ+zvᵢ. The Lean definitions use the reference triangle directly.

Both the law and the coefficients are existential. Individual coordinates can have different distributions. The same map M controls all five sides. In particular a=0 is permitted. Taking M proportional to the identity gives a constant density in the side parameter, with total weight proportional to the area of the cone from 0 to the side. The choice M=0 and a=n/area(K) recovers the forward implication from uniform marginals.

See [motion_iff, linear_density and cone_iff](OrbitLaw.lean). [motion_original, original_joint and all_counts_motion](OrbitOriginal.lean) return to the unshifted input and the exact [problem predicate](Statement.lean). The output law has **all** normalized area marginals and almost surely sums to ng. The equivalence holds separately on each pentagon, so only counts 3,4,5 have to be settled on it.

## Why the converse holds

If complete mixability fails, start with the [global separating test](GlobalFloor.lean) and add a small constant d>0 while keeping its integral negative. Every zero-sum tuple now has total price at least nd, everywhere in the plane. See [MarginFloor](MarginFloor.lean).

Minimize the signed integral over orientation-preserving linear images of K. [LinearImages](LinearImages.lean) proves the change of variables by signed triangles, even at singular maps. [OrbitMinimum](OrbitMinimum.lean) uses the closed linear subspace of images of the vertex list and a closed determinant half-space. The earlier radius estimate bounds every negative candidate. Singular images have zero score, so a negative minimum must occur at a nonsingular image L.

Pull the test back by L. It has negative integral on the original K and keeps the uniform positive gap on zero-sum tuples. Perturb L on the right by I+tM with both signs of t. At the minimum the derivative vanishes. The [vertex variation formula](AreaFlux.lean) identifies this derivative, up to the positive determinant of L, with precisely the sum of the side terms in the displayed formula. Testing the pooled identity with this price gives a strictly positive left side and a nonpositive right side, a contradiction.

[OrbitCosts](OrbitCosts.lean) also gives a sufficient certificate on the original coordinates. Take finitely many triples of columns, each column summing to ng. Give the triples nonnegative weights with at least one positive weight. If the weighted sum of all row simplex integrals equals a nonnegative multiple of the polygon integral plus the first variation from one linear motion about g, the required coupling follows. This test allows degenerate rows.

## Verification and scope

The result is a reduction of the pentagon case of [Wang's question](https://doi.org/10.1214/14-PS250). Finding such a law for every pentagon at the three short counts is open here. No priority or platform acceptance is claimed.

See the [centered audit](OrbitLawAudit.lean), [original signature audit](OrbitOriginalAudit.lean), [finite certificate audit](OrbitCostsAudit.lean) and [reproduction instructions](README.md#reproduction). Ten modules were rebuilt in a fresh output directory against 111 source-hash-matched published imports.
