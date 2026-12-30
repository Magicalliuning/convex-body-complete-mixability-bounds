# One pair inequality for three, four and five copies

Liuning Peng (Magicalliuning) with OpenAI Codex assistance in mathematical research, formalization and verification. December 2026.

Let P be a compact convex pentagon with nonempty interior and exactly five extreme points. Write U for its normalized area law, g for its area centroid and R(z) = 2g−z.

## An exact test at the same pentagon and count

For n in {3,4,5}, [`two_site_iff`](TwoSite.lean) proves that n-copy complete mixability **fails if and only if** there are two continuous real functions f,H on the plane such that

    ∫ f dU < 0,
    H(x+y−g) ≤ f(x)+f(y)             for all x,y in P,

and the one condition in the row for n holds.

| n | Additional condition |
|---|---|
| 3 | f(x) + H(R(x)) ≥ 0 for all x in P |
| 4 | H(R(z)) = −H(z) for every z in the plane |
| 5 | f(x) + H(z) + H(3g−x−z) ≥ 0 for every x in P and every z in the plane |

In particular each inequality uses at most two freely varying points. For four copies H can be chosen odd about g. For five copies z is unrestricted. The functions can differ across counts. By [`all_iff_no_two_site`](TwoSite.lean), ruling out these three alternatives for one P is equivalent to all counts on that P. This criterion still involves functions on a continuum.

**From functions to failure.** In a constant-sum tuple, replace each disjoint pair x,y by x+y−g and use its H value as a lower bound for the pair's cost. At three copies this leaves one single point and a reflected point. At four the two pair values cancel. At five the second pair point is determined by the first pair point and the single point. The sum of costs is therefore nonnegative. Integration contradicts the negative mean under any joint probability law with all marginals U.

**From failure to functions.** Compact duality gives a continuous f with negative mean. Adding a small positive constant makes the tuple inequality strict on the prescribed sum. [A compactness argument](PairPenalty.lean) gives a finite L ≥ 0 for which every tuple in the product satisfies

    Σ f(xᵢ) + L ‖Σ xᵢ − ng‖ ≥ 0.

Take H(z) to be the minimum, over a,b in P, of f(a)+f(b)+L‖a+b−g−z‖. It is continuous since all functions being minimized have the same Lipschitz bound in z. Substituting minimizers for one or two pairs proves the displayed conditions, with H(z)+H(R(z)) ≥ 0 at four copies. In that case replacing H by (H−H∘R)/2 only lowers it and gives the stated oddness.

## A sufficient route using only triples

[PairedTriple.lean](PairedTriple.lean) treats a joint law of X,Y,Z, each with marginal U, with X+Y=b(Z) almost surely. For continuous b this is equivalent to the following inequality for all continuous functions f,h on the plane.

    If  f(x)+f(y)+h(z) ≥ 0  whenever x,y,z belong to P and x+y=b(z),
    then  2∫ f dU + ∫ h dU ≥ 0.

For b(z)=3g−z this is exactly the original three-copy requirement. For b(z)=z+g call it the replacement condition. [`advance`](PairAdvance.lean) proves that the replacement condition takes an existing n-copy law to an (n+1)-copy law for any positive n. One can think of replacing Z by X,Y, which increases the sum by g. The formal proof uses the continuous pair minimum above to join the two dual inequalities, so it requires no assumption on conditional densities. Thus the two triple laws **together suffice** for all counts. A failure of the replacement condition alone would not refute the pentagon statement.

## A finite test for the replacement condition

[TripleRows.lean](TripleRows.lean) uses two independent antisymmetric arrays G,J on labels, one for the two outputs and one for the input. Coincident sites must agree and collinear triples have zero circulation. Write V(G,a,b,c) for circulation divided by the signed doubled area of the ordered triangle. Let ∂G be the sum on the five oriented sides of P.

Use any three columns of site labels (xᵢ,yᵢ,zᵢ), i = 1,2,3, with xᵢ+yᵢ=zᵢ+g. Whenever all three row triangles are nondegenerate, impose

    V(G,x₁,x₂,x₃) + V(G,y₁,y₂,y₃) + V(J,z₁,z₂,z₃) ≥ 0.

If these finite linear constraints force 2∂G+∂J ≥ 0 then the replacement condition holds. The row inequality follows by common barycentric interpolation of three columns. Separate signed triangle integration formulas give the output and input boundary integrals.

[TriplePick.lean](TriplePick.lean) gives one explicit finite set of 36 labels. It includes the five vertices, g, a boundary pair summing to each vertex plus g, and two trial pairs for each vertex a as first output. Each trial checks a line intersection for y and y+a−g. If either point is outside P, use y=g. The side checks guarantee membership. Repeated labels are allowed. All placements use only arithmetic and comparisons on the vertices and finite indices. The proof does not require the trial pairs to be distinct.

Combining this test with the [ordinary three-copy boundary test](FiniteRim.md) suffices for all counts. Universal success of these finite tests has not been established.

## Reproduction and scope

Use the [documented environment](README.md#reproduction) and run `bash verify.sh twosite.modules` for the 11-module analytic argument, or `bash verify.sh triple.modules` for all 108 modules including the geometric tests. See the audits for [replacement](PairAdvanceAudit.lean), [the exact equivalence](TwoSiteAudit.lean) and [the finite linear implication](TriplePickAudit.lean). The incremental check recompiles nine modules with 99 source-hash-matched published imports.

The problem is the pentagon case of [Wang's Open Problem 5](https://arxiv.org/abs/1411.6190). The finite construction uses common barycentric interpolation following [Grunspan's treatment of quadrilaterals](https://zenodo.org/records/25563853) and earlier edge integrals in this repository. No priority or platform acceptance is claimed.
