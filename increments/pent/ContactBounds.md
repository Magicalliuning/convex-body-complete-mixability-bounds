# A quantitative restriction on contact triangles for five copies

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. December 2026.

For any compact convex pentagon P with nonempty interior and exactly five extreme points, write g for the centroid of normalized area and let

    K = {g − (z−g)/100 | z ∈ P}.

If five-copy complete mixability fails, a contact triangle T exists with the following properties.

* K lies in the **interior** of T. Consequently |T| ≥ |P|/10000.
* Write g = ua+vb+wc in terms of its vertices, with u ≤ v ≤ w. Then

      1/101 < u < 20/73,   w < 60/73,   v < 20/73 or w < 40/73.

* The [earlier contact and reflection restrictions](ThreeContacts.md) apply to the same triple.

The main statements are [forces_restricted and bounded_counts](ContactBounds.lean). The occurrence of a triangle meeting these necessary conditions alone would not prove failure. Eliminating the remaining five-copy configurations and treating three and four copies remain open in this project.

## The exclusion for all zeros

[Separator](ShiftCost.lean) requires a continuous nonnegative F, a constant M>0, average cost below M/5 on P, and total cost at least M on every five-tuple in P summing to 5g. No contact set is assumed. [Separator.avoids](Displaced.lean) proves that a closed segment joining any two zeros of F in P misses K.

Suppose two zeros bracket x₀=g−(z−g)/100 on their line. Work with the [coordinates of a parallel centroid chord](Chord.md), with unit central width, unit area and endpoints −L,R. Pull the cost back by the homothety S(x)=(197x+3z)/200. Its center image satisfies 2S(g)=5g−3x₀. For the two zeros written as x₀+(197/200)ar and x₀+(197/200)br, where r is the coordinate vector and b ≤ 0 ≤ a, the possible two-point sums for the pullback include the four shifts −3a, −2a−b, −a−2b, −3b relative to 2g.

Moving each zero a fraction 1/101 towards z puts it on the central chord. Thus the spacing h=a−b is at most 202/197, hence at most 513/500. The [single-reflection estimate](Offset.md) excludes shifts in [−124L/197,124R/197] since those would have original reflection sums in 2g+(13/20)(P−g). Using L,R ≤ 2/3 gives the end conditions for [Spread](Spread.lean).

## The extra margin in the integral

At height y in [0,3/8], set B=2−81y/40. By [parallel chord comparison](Chord.md), opposite sections have lengths totaling at least B and individually at least 1−9y/8. A length q can be matched if

    0 < q ≤ 1−9y/8,   q+183/200 ≤ B,   h+q ≤ B,
    and either q ≤ h or h+2q ≤ B.

For the last alternative a single allowed shift suffices. Otherwise split between adjacent shifts as in [IntervalMatch](IntervalMatch.lean). [SpreadBudget](SpreadBudget.lean) checks the following choices on successive parts of the band.

| Range of h | Breakpoints | Successive values of q |
|---|---|---|
| h ≤ 1/2 | 134/405 | 3/4−81y/80, then B−183/200 |
| 1/2 ≤ h ≤ 3/5 | 9/50 and (217/200−h)40/81 | 1−h/2−81y/80, then h, then B−183/200 |
| 3/5 ≤ h ≤ 183/200 | 97/405 | 3/5, then B−183/200 |
| 183/200 ≤ h ≤ 513/500 | 74/2025 | 9/10, then B−513/500 |

In every range, multiplying the integral of q over the band by (197/200)² still gives more than 1/5. The smaller copy is contained in P, so its contribution alone contradicts the average-cost bound.

## Returning to the triangle

For a point z in P write its affine coordinates in T as r,s,t. They can have either sign. If the largest ratio d among r/u,s/v,t/w were at least 101, then (dg−z)/(d−1) would have nonnegative coordinates summing to one, with one zero. This point is also in K, by applying the defining reflection and scaling to g+100(z−g)/(d−1). The exclusion therefore gives r<101u, s<101v, t<101w. Taking z at the three vertices gives the strict lower bounds. The same inequalities place the entire reflected copy in the interior, as verified in [ContactRatio](ContactRatio.lean) and [InnerTriangle](InnerTriangle.lean).

For the upper bounds, consider a prefix of three points selected with integer multiplicities i,j,k from the contacts. If 20i ≤ 73u, 20j ≤ 73v, 20k ≤ 73w, then the remaining sum lies in 2g+(13/20)(P−g). The prohibited choices (1,1,1), (0,0,3), (0,1,2) give the displayed bounds. [RatioAudit](RatioAudit.lean) and the [replay instructions](README.md#reproduction) cover the full chain.
