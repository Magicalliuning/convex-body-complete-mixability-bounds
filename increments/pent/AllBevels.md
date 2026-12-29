# Every equal cut of a parallelogram, at every copy count

Liuning Peng (Magicalliuning), with OpenAI Codex assistance in mathematical exploration, certificate search and Lean formalization. December 2026.

## Result

Let 0 < p < 1. Take an origin o and linearly independent planar vectors r,s. For the convex hull of

    o,  o+r,  o+r+ps,  o+pr+s,  o+s

the normalized area distribution is n-completely mixable for every integer n ≥ 3. The two added vertices use the **same** fraction p on their respective sides. [bevel_images](BevelAll.lean) includes the pentagon hypotheses and the original Left to Solve probability-law conclusion. Both orientations are allowed.

In unit coordinates this is the part of the unit square with x+y ≤ 1+p. The result covers cuts arbitrarily close to the triangle and square limits. Equivalently, given the counterclockwise vertices A,B,C,D,E of a full-dimensional convex pentagon, it is enough to have

    AB ∥ DE,    AE ∥ BC,    BE ∥ CD.

[BevelCuts.lean](BevelCuts.lean) proves the coordinate recovery and the resulting criterion. In the basis AB, AE the first two parallelisms give C=(1,p), D=(q,1). The third gives p=q and the orientation inequalities give 0<p<1. The file also gives the residual all-pentagon equivalence, excluding these shapes. Other pentagons remain open here.

## Exact interval certificates

The proof uses the [interpolation and mirror argument](Bevel.md) over a finite cover of the entire parameter interval. Each entry below links to the full lists of integer polynomials and the proof that uses them. The final column counts representative tables before taking coordinate mirrors.

| Copies | Range | Source | Tables |
|---|---|---|---|
| 3 | 0 to 9/20 | [Early3](Early3.lean) | 7 |
| 3 | 9/20 to 3/5 | [Mid3](Mid3.lean) | 7 |
| 3 | 3/5 to 7/8 | [High3a](High3a.lean) | 18 |
| 3 | 7/8 to 1 | [High3b](High3b.lean) | 18 |
| 4 | 0 to 1/4 | [Early4](Early4.lean) | 7 |
| 4 | 1/4 to 9/20 | [Cross4](Cross4.lean) | 7 |
| 4 | 9/20 to 3/5 | [Mid4](Mid4.lean) | 8 |
| 4 | 3/5 to 1 | [Late4](Late4.lean) | 8 |
| 5 | 0 to 1/12 | [Early5a](Early5a.lean) | 12 |
| 5 | 1/12 to 1/5 | [Early5b](Early5b.lean) | 12 |
| 5 | 1/5 to 9/20 | [Cross5](Cross5.lean) | 9 |
| 5 | 9/20 to 3/5 | [Mid5](Mid5.lean) | 8 |
| 5 | 3/5 to 1 | [Late5](Late5.lean) | 8 |

For a range from a to b we use p=(a+bt)/(1+t) with t positive. [ExtendRay.lean](ExtendRay.lean) lets a nonzero polynomial with nonnegative integer coefficients serve as a positive multiplier on this open ray. The exact closedness argument in [BevelTransport](BevelTransport.lean) then includes each junction in (0,1).

Every table has three columns with the same vector sum. A representative and its coordinate mirror can be combined before expanding the row contributions. For the four ranges with additional points on the coordinate axes, [FlatAxis.lean](FlatAxis.lean) uses zero circulation on collinear triples to account for every edge. Signed area times the corresponding signed coefficient equals the same nonnegative weight in every row of a table. The sum of the resulting circulations over the tables is a strictly positive polynomial times the polygon boundary circulation. This proves the dual test. The construction uses the common barycentric device from [Grunspan v2](https://zenodo.org/records/25563853) and count addition as in [Kulhia v2](https://zenodo.org/records/25421222).

A finite numerical search and polynomial elimination supplied candidates. [PolyVerify.lean](PolyVerify.lean) and the individual modules check the coefficient identities and signs in the Lean kernel. No external solver, numerical tolerance or polynomial oracle is needed for replay.

## Additional check

The earlier [four-copy limitation example](Trim.md) occurs at p=1/31 after scaling by 31/32. The theorem `trimmed_all` now proves that this same pentagon has the exact laws at **every** count n ≥ 3 while still failing the universal weighted pair test for four copies.

See [AllBevelAudit.lean](AllBevelAudit.lean) and [reproduction instructions](README.md#reproduction). No priority or platform acceptance is claimed.
