# Eight or more copies for every pair of independent corner cuts

Liuning Peng (Magicalliuning), with OpenAI Codex and earlier AI assistance for the certificate search, formalization and verification. December 2026.

## The two conclusions

Let ABCDE be the vertices of a compact full-dimensional convex pentagon P in counterclockwise order. Assume AB ∥ DE and AE ∥ BC, with no further parallelism assumption.

* At least one of three-copy and five-copy complete mixability holds on P. See [`parallel_three_or_five`](SkewEither.lean).
* Every n ≥ 8 works. [`from_eight`](SkewEight.lean) gives the original joint-law predicate. The [four-copy theorem](SkewFour.md) covers 4, and concatenation gives 8. For 9 use 3+3+3 or 4+5 on the same body, according to the disjunction. The [unrestricted pentagon theorem](Ten.md) supplies n ≥ 10.

The disjunction alone leaves open which counts hold below 8. It also gives an all-count result in the overlap described below.

## Where five copies hold

After an affine change of coordinates and exchanging the two axes if necessary, take

    K = conv{(0,0), (1,0), (1,u), (v,1), (0,1)},     0 < v ≤ u < 1.
    D = 1+u+v−uv,     S = 5(1+(u+v²(1−u))/D)/3.

Thus S is five times the first coordinate of the area centroid. Five copies hold whenever **u ≥ 7/27 and v ≤ 1/2**. More precisely, the following individual certificates have inclusive inequalities unless noted. Their hypotheses require 0 < u,v < 1.

| Region | Conditions | Birkhoff blocks | Shared triangles |
|---|---|---:|---:|
| [AC](SkewFiveAC.lean) | v ≤ 1/2, 2+v ≤ S | 4 | 28 |
| [A2Lo](SkewFiveA2Lo.lean) | v ≤ 6/25, 2 ≤ S ≤ 2+v | 15 | 51 |
| [A2Mid](SkewFiveA2Mid.lean) | 6/25 ≤ v ≤ 1/2, 2+(v−6/25)/2 ≤ S ≤ 2+v | 7 | 43 |

[SkewCutRange.lean](SkewCutRange.lean) verifies the split. In the lower range, S < 2 is equivalent to

    u(1−v)(4+5v) < 1+v−5v².

The largest possible threshold for u is 7/27, attained at v = 1/10. Replacing 7/27 by 1/4 in this arithmetic step fails, for instance at u = 51/200, v = 1/10. This example concerns the partition only. In the middle range the A2Mid lower bound follows already from u ≥ 1/4 and v ≤ u. A [rational parametrization](SkewStrip.lean) also isolates the range 0 < v < 1/5 and 49/25 < S < 2.

The outstanding three-copy corner of the [earlier wide region](SkewThreeWide.md) has u > 1/2, v(1+u) < u. This implies v < 1/2. Every such corner therefore has five copies. In particular, if 7/27 ≤ u < 1, 0 < v ≤ min(u,1/2), and either u ≤ 1/2 or u ≤ v(1+u), [`mixed_counts`](SkewEither.lean) gives every n ≥ 3.

## Verification and attribution

The column library [SkewFiveBase.lean](SkewFiveBase.lean) is included for reproducibility, identical to the [prior public version](https://github.com/Magicalliuning/math-research-supplements/blob/2df6d199303c41ca83cfacdd235ed31b952c8c67/increments/2026-12-30/pentagons/SkewFiveBase.lean). It proves the support and sum constraints on the columns. The three new regions use the [shared-triangle criterion](BirkhoffShared.lean) and [finite permutation and edge checks](SkewFiveFast.lean), building on the common barycentric method of [Grunspan](https://zenodo.org/records/25563853).

For each positive parameter chart, Lean checks the nonnegative polynomial matrices, their common row and column sums in each block, the nonzero determinants at every used slot, the aggregate weight of each triangle and the cancellation of internal edges. The respective integer arrays are [AC](SkewFiveACData.lean), [A2Lo](SkewFiveA2LoData.lean) and [A2Mid](SkewFiveA2MidData.lean). Closure handles the finite endpoints. No numerical solver result is assumed.

See [the last audit](SkewEightAudit.lean), [the disjunction audit](SkewEitherAudit.lean) and the [replay instructions](README.md#reproduction). The incremental verification builds the new modules in an empty directory against source-hash-matched public imports. No priority or platform acceptance is claimed.
