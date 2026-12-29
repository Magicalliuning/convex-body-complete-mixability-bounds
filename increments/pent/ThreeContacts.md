# Five copies force three independent contacts in any failure

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. December 2026.

Let P be a compact convex pentagon with interior and exactly five extreme points, and let g be the centroid of normalized area. [ThreeContacts.lean](ThreeContacts.lean) proves that any failure of five-copy complete mixability yields **three affinely independent contact points whose triangle contains g strictly inside**. This eliminates the one- and two-point possibilities and all zero barycentric weights in the earlier contact reduction.

The geometric conditions in [TriangleTest](ThreeContacts.lean) are necessary for a failure. Their simultaneous impossibility remains to be shown. The file also proves the exact all-count equivalence with a three-copy assertion, a four-copy assertion and the five-copy assertion restricted to pentagons passing that test.

## A statement for the whole zero set

By the [contact normalization](PGap.lean), failure provides a continuous nonnegative F, a constant M > 0 and at most three affinely independent zeros in P spanning g convexly, with

    5 ∫_P F < M |P|,
    F(x₁)+⋯+F(x₅) ≥ M whenever xᵢ ∈ P and x₁+⋯+x₅=5g.

[no_line](NoLine.lean) excludes g from every closed segment between **any** two zeros of F in P, including coincident points.

Use the [normalized coordinates](Chord.md) on the line of two purported zeros, with the origin at g, central chord [−L,R] and area 1. Write the two coordinates as a ≥ 0 and b ≤ 0. The remaining sums for the two free points after choosing three zeros, with repetitions allowed, are

    t, t+h, t+2h, t+3h      where t=−3a and h=a−b ≤ 1.

Each such sum requires the two costs to total at least M. The [offset estimate](Offset.md) excludes the entire interval [−13L/20,13R/20] from the list. Otherwise integration over a single reflection domain gives a contradiction. In particular the first sum is at most 9/10−2L and the last is at least 2R−9/10, since L,R ≤ 2/3.

## Matching opposite sections

Fix a nonnegative height y. Let the sections at y and −y be [i,j] and [k,l] of lengths A,B. The midpoint of any pair belongs to the central chord, so i+k ≥ −2L and j+l ≤ 2R.

[IntervalMatch.lean](IntervalMatch.lean) shows that the two section integrals sum to at least Mz when

* 0 < z ≤ min(A,B), h+z ≤ A+B and either z ≤ h or 3z ≤ A+B,
* the first sum is at most j+l−z and the last is at least i+k+z.

If one of the sums is in [i+k+z,j+l−z], match subintervals of length z by that reflection. Otherwise two consecutive sums straddle the interval. For the lower sum s, match length w=s−i−k at the lower ends. The hypotheses give 0 ≤ w ≤ z and h ≥ z. For the upper sum use the remaining length z−w, ending at the coordinates p=min(j,i+h) and q=i+k+h+z−p. These pieces fit and are disjoint up to endpoints. The proof integrates inequalities on intervals directly, so no measurable selection of matchings is required.

[MatchBand.lean](MatchBand.lean) applies the chord bounds for 0 ≤ y ≤ 3/8. They allow the following choices.

| Spacing | Lower part | Upper part | Switch height |
|---|---|---|---|
| h ≤ 9/10 | 2/3−27y/40 | 11/10−81y/40 | 26/81 |
| h ≥ 9/10 | 9/10 | 1−81y/40 | 4/81 |

Both integrals of z over the band are strictly greater than 1/5. [MatchEnergy.lean](MatchEnergy.lean) checks the strict inequalities by rational arithmetic. The average of F is therefore greater than M/5, contradicting the assumed failure. Applying this to the selected zeros proves the assertion.

See [ContactAudit.lean](ContactAudit.lean) for the checked declarations, [Statement.lean](Statement.lean) for the problem interface and the [reproduction instructions](README.md#reproduction). The three-contact case remains open here, as do the unrestricted three- and four-copy questions.
