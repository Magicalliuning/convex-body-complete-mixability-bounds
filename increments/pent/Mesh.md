# One resolution for pentagon shapes and the finite tests

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. The [project notes](README.md) describe sources and reproduction. The previous [grid argument](Grid.md) counted actual failures of complete mixability. Here the count uses explicit finite systems of linear inequalities.

## The system

Choose a positive integer N and a copy count n in {3,4,5}. Use four integers from 0 to N−1, divide them by N to obtain u,v,p,q and keep only points in the strict [domain D](Grid.md). Write the ordered polygon vertices as

    O = (0,0),   A = (u,−p),   B = (1,0),   C = (0,1),   D = (−q,v).

Its three fan triangles OAB, OBC, OCD have doubled areas p, 1, q. Let g be the area centroid. Three times g is the weighted average of the vertex sums of these triangles with the same weights.

Set m = ⌊log₄ N⌋, r = 4/2ᵐ. Subdivide each triangle m times by joining its three side midpoints. More precisely, an ordered triangle (a,b,c) has children

    (a,w,v), (w,b,u), (v,u,c), (u,v,w),

where u,v,w here denote the midpoints of bc, ca and ab. Label each final triangle separately. Its first vertex is the representative Dᵢ and its weight aᵢ is the **original fan triangle's** doubled area. The common area factor 4⁻ᵐ cancels. There are 3·4ᵐ ≤ 3N labels.

A grid point is rejected if there are integer values hᵢ satisfying

    Σᵢ aᵢ hᵢ ≤ −1,

and, for every ordered n-tuple of labels (with repetitions),

    ‖Σⱼ Dᵢⱼ − ng‖₂² ≤ (2nr)²    implies    Σⱼ hᵢⱼ ≥ 0.

The distance comparison is determined before solving for h. The test uses rational data at grid points, with coordinates and comparisons represented over the reals in Lean. There are at most (3N)ⁿ tuple constraints. Real feasibility and integer feasibility agree. Scaling and componentwise rounding up preserve the tuple inequalities, and sufficiently large scaling pays for the rounding error in the weighted sum. No bound on the absolute integer values is needed for that equivalence. The [bounded version](Height.md) uses a different normalization of the strict negative sum.

## Exact conclusions

Write R(n,N) for the number of rejected parameter tuples at that resolution. [MeshInteger.lean](MeshInteger.lean) proves the following results.

- **One witness.** The arbitrary-pentagon claim fails if and only if one of these systems has a witness, for some n in {3,4,5}, one N ≥ 1 and one strict grid point. A single verified rejection therefore disproves the original conjecture within its stated scope.
- **Density.** Failure is also equivalent to the existence of a fixed n in {3,4,5} and K ≥ 1 such that R(n,N) ≥ ⌊N/K⌋⁴ for every N ≥ K.
- **Positive direction.** The arbitrary-pentagon claim holds if and only if, for each of the three counts and every K ≥ 1, there is some N ≥ K with R(n,N) < ⌊N/K⌋⁴.

These statements do not supply a cutoff for N. No violating integer vector or proof of the required rejection bound is claimed. The size bound is per shape. Enumerating all shapes and tuples could be expensive.

## Proof

[Mesh.lean](Mesh.lean), [MeshSize.lean](MeshSize.lean) and [MeshWeights.lean](MeshWeights.lean) verify the four equal-area subdivisions, the exact integral decomposition by edge cancellation and the diameter bound. Every point of a final triangle lies within r of its representative.

**From a discrete witness to a real failure.** For a vector h satisfying the tuple inequalities set M = Σᵢ |hᵢ| and L = nM/r. The continuous function

    F(x) = minᵢ [hᵢ + L max(0, ‖x−Dᵢ‖₂−r)]

is bounded above by the corresponding hᵢ on each triangle. Its integral is therefore negative if the weighted sum is negative. On an exactly centered tuple, choose minimizing labels separately. If every selected distance is at most 2r, the tuple inequality applies. Otherwise one penalty exceeds nM, which covers even the sum of n worst label values. Thus the integral inequality required of an actual joint law fails. See [MeshDual.lean](MeshDual.lean) and [MeshFan.lean](MeshFan.lean).

**From a real failure to many finite witnesses.** Use the [strict continuous separator](GridReduction.lean). Compactness of the simplex coordinates gives a neighborhood of the shape and a positive tolerance for the sum in which its tuple inequalities remain nonnegative. The integral stays negative with a fixed margin. Uniform continuity on a fixed compact ball then makes the values at the representatives give negative weighted sum for every sufficiently fine subdivision throughout a smaller open neighborhood. [MeshGap.lean](MeshGap.lean) proves this uniform assertion. By the grid counting argument, enough sites enter that neighborhood at each sufficiently large N. The depth ⌊log₄ N⌋ tends to infinity, so the same N can be used for both roles. See [MeshGrid.lean](MeshGrid.lean) for the real-valued versions and [MeshAudit.lean](MeshAudit.lean) for the checks.
