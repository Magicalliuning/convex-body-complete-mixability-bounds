# A fixed twelve-point test for the remaining three-copy corner

Liuning Peng (Magicalliuning) with OpenAI Codex assistance, December 2026.

## What it reduces

For the unit square with a corner removed, write

    K(u,v) = conv{O=(0,0), B=(1,0), C=(1,u), D=(v,1), E=(0,1)}.

By the [earlier three-copy proof](SkewThreeWide.md), after exchanging coordinates when needed, any three-copy failure in this family must satisfy

    1/2 < u < 1,     0 < v < u/(1+u).

[SkewRimCut.lean](SkewRimCut.lean) gives an explicit finite linear feasibility test for each such real pair. There is no choice of auxiliary points. A genuine failure produces a feasible array at the same two parameters, possibly exchanged. Infeasibility for every pair in that range suffices for three copies on every pentagon with two pairs of parallel sides, including all invertible affine images. A feasible array alone would not disprove mixability. Universal infeasibility remains to be shown.

## Five columns

Write three times the area centroid as (1+f,1+g). With D₀ = 1+u+v−uv,

    f = (u+v²(1−u))/D₀,   g = (v+u²(1−v))/D₀,
    a = (f−v)/(1−v),     b = g+(1−u)a.

[SkewThreeRim.lean](SkewThreeRim.lean) proves 0 < a < 1, 0 < g < b < u, and b < 1+g−u < 1. In particular the bound b < u follows from

    D₀(1−v)(u−b) = (1−u)v² + u²(1−v).

In addition to the five vertices, use the following seven points on the edges.

| Label | Position |
|---|---|
| 5 | (f,0) |
| 6 | (1,g) |
| 7 | (f−v,0) |
| 8 | (0,1+g−u) |
| 9 | (0,b) |
| 10 | aC+(1−a)D |
| 11 | (1,b) |

Number O, B, C, D, E from 0 to 4. Each of the following columns sums to three times the centroid.

    (0,10,11),  (1,9,10),  (2,5,8),  (3,7,6),  (4,5,6).

## The finite inequalities

Write Xᵢ for the point with label i. An unknown real array A on the twelve labels must be antisymmetric and satisfy

    A(0,i)=0,     A(1,2)=A(1,4)=0,     A(2,3)+A(3,4)=−1.

On collinear triples impose A(i,j)+A(j,k)+A(k,i)=0. Choose three of the five columns in nondecreasing order, with repetition. Keep the first fixed and permute the other two independently. If all three rows give nonzero determinants, require

    Σ rows (i,j,k)   [A(j,k)+A(k,i)+A(i,j)] / det(Xⱼ−Xᵢ,Xₖ−Xᵢ) ≥ 0.

There are at most 35 · 6² row arrangements to consider before discarding zero determinants and duplicates. Once u and v are fixed all coefficients are explicit. The test uses the [normalized edge-functional argument](Force.lean) with the same two pinned edges throughout the chart. Its determinant is −g−(1−u)f, strictly negative. The common barycentric construction follows the approach of [Grunspan](https://zenodo.org/records/25563853) for quadrilaterals.

## Reproduction

See the [build instructions](README.md#reproduction), [column checks](SkewThreeRimAudit.lean) and [linear-test checks](SkewRimCutAudit.lean). The incremental check uses a fresh output directory with source-hash-matched previously compiled imports. No priority or platform acceptance is claimed.
