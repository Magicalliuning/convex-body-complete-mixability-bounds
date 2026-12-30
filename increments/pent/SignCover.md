# Two sign families for the full pentagon problem

Liuning Peng (Magicalliuning) with OpenAI Codex assistance in mathematical research, formalization and verification. December 2026.

## Exact scope

[short_cases](TripleChart.lean) and [all_independent](IndependentSigns.lean) reduce the complete pentagon assertion **in both directions** to counts 3,4,5 on two families. All parameters can be chosen independently on positive or nonnegative half-lines. No comparison among the four inputs is needed in the latter version. An actual failure of complete mixability in either family is an original five-extreme-point counterexample. The additional finite linear tests below are sufficient, and their failure alone gives no counterexample.

## Geometry

Write vertices O,A,B,C,D in counterclockwise order. Call a diagonal safe if subtracting its two endpoints from three times the area centroid leaves a point strictly inside the polygon. By the [two-diagonal theorem](Diagonals.md), two disjoint safe pairs cover four vertices. If the remaining vertex belongs to no safe pair, call it O. Otherwise three safe diagonals cover the five vertices. Rotate the list so two of the three share O.

The first case uses AC and BD. In the second case OB, OC and AD are safe. [DiagonalSigns](DiagonalSigns.lean) proves the rotation claim and analyzes reflection. In unit affine coordinates write

    O=(0,0),    A=(u,−p),    B=(1,0),    C=(0,1),    D=(−q,v).

Set Z=uv−pq. Strict convexity follows from u,v,p,q>0, u<1+p, v<1+q and Z>0. Arrange p≥q by reflection. Define

    L = p(q+u−Z) − q(1+q−v),
    R = q(p+v−Z) − p(1+p−u),
    M = Z − (1+p−u)(1+q−v).

These are the three tests at OB, OC and AD. Positivity means safety. The identity L−R=(p−q)(1+p+q−Z) gives L≥R. [SignCover](SignCover.lean) proves that every pentagon can be placed in **either L≤0 or R>0 and M>0**. Every parameter choice retained by the theorem actually gives a pentagon.

## Independent parameters

For the first family use k,t,p,w with

    0 < k ≤ 1,    t > 0,    D₀ = 1+t(1+t−k),
    0 < p < t/D₀,    0 < w ≤ (t−pD₀)/(t−p),
    u = pk/t,    v = w+pt,    q = pk.

The inverse uses k=q/p, t=q/u and w=v−pt. The [first-family calculation](IsolatedChart.lean) proves the necessary signs, including t>p. The two upper bounds can independently be parameterized by dividing each by 1 plus a new variable, positive for p and nonnegative for w. Similarly put k=1/(1+a) with a≥0.

For the other family choose p≥q>0, t>0, and

    0 < b < min( (1+p+q)/(1+p+(1+q)t),  p/t+1+q−p/q ),
    u = 1+p−tb,    v = 1+q−b.

Here t=(1+p−u)/(1+q−v) and b=1+q−v. [TripleChart](TripleChart.lean) proves the interval equivalence. To make all four inputs independent choose q>0, a≥0, x,y>0, then set p=q+a and t=p/(x+max(0,p/q−1−q)). Divide the displayed minimum by 1+y to obtain b. [IndependentSigns](IndependentSigns.lean) covers the endpoints on the closed half-lines as well.

## Three-copy columns

For the second family complete OB, CO, DA by their unique third points. For the first family complete AC and BD in this way. The third column there uses O and one point on each of AB and CD. Write T=1+p+q and F=(1−u)(1−v)−pq. In the directions from B to A and C to D choose fractions

    −L/(TF),   −R/(TF)     if p ≠ q,
    p/T,       q/T         if p = q.

[SignWords](SignWords.lean) proves that the first denominators are strictly positive when used and that the fractions always lie in the allowed intervals. The equal-ear formula also works in the parallel limit F=0. [SignTables](SignTables.lean) supplies the balanced columns, vertex positions and a sufficient finite linear test. Success on all inputs remains open. Additional columns can be useful.

## A separate chart

[ApexFrame](ApexFrame.lean) shows there is always a side whose opposite supporting line touches the middle vertex of the complementary chain alone. Otherwise the choice of the higher neighbor would alternate around a five-cycle. [ApexPositive](ApexPositive.lean) thus gives a single chart with independent x,y,q,z>0. Put p=q+z, u=p+x/(1+x), v=q+y/(1+y). The seam z=0 follows by continuity of the signed integral of a separating test.

## Verification

This is a reduction for [Wang's question](https://doi.org/10.1214/14-PS250). See the [parameter checks](IndependentSignsAudit.lean), [column checks](SignTablesAudit.lean), [supporting-line checks](ApexPositiveAudit.lean) and [replay instructions](README.md#reproduction). The staged build checked 12 modules against 119 published imports matched by source hash. No priority or platform acceptance is claimed.
