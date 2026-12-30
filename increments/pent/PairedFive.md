# Five copies for every convex pentagon with two parallel pairs

Liuning Peng (Magicalliuning), with AI assistance in the earlier certificate library and OpenAI Codex assistance in the new strip certificate, mathematical argument and Lean verification. December 2026.

## Statement

Let A,B,C,D,E be the vertices in counterclockwise order of a compact convex pentagon with interior. Suppose AB is parallel to DE and AE is parallel to BC. [`parallel_five`](SkewFiveGlobal.lean) gives a joint probability law of five points, each distributed as normalized area in the pentagon, with almost surely constant vector sum. The sum is five times the area centroid by the [first-moment identity](lib/PentagonBase.lean).

In unit coordinates this covers

    K(u,v) = conv{(0,0), (1,0), (1,u), (v,1), (0,1)},       0 < u,v < 1.

Both orientations of an invertible affine image are included in `affine_five`. There is no equality, separation or rationality assumption on the two cut parameters.

## Remaining counts

This family already has [four copies](SkewFour.md). Theorem `parallel_iff_three` now proves that all counts n ≥ 3 for any **one** pentagon in the family are equivalent to three copies on that same pentagon. With the [earlier three-copy coverage](SkewThreeWide.md), `corner_iff` proves the all-count statement for the whole family equivalent to three copies on

    1/2 < u < 1,       0 < v,       v(1+u) < u.

A true failure in this corner would give an original five-extreme-point counterexample. The inequalities by themselves imply no failure. See also the [twelve-point sufficient test](Rim.md). The all-count statement for arbitrary pentagons remains open here.

## The last five-copy strip

Order v ≤ u by coordinate exchange and let (S,T) = 5g where g is the area centroid. [The previous partition](TwoRegions.md) left only

    6/25 < u < 7/27,       0 < v < 1/5,       49/25 < S < 2.

The new [strip proof](SkewFiveSliver.lean) only needs 0 < u < 1 and the last two displayed conditions. Use positive parameters x,y and the [inverse chart](SkewStrip.lean)

    S = (49+50x)/(25(1+x)),    v = y/(5(1+y)),
    u = ((3S−5)(1+v)−5v²) / ((1−v)(5(1+v)−(3S−5))).

The two columns are the ones used for [the lower square](LowerSquare.md). They consist of the first, second and fourth vertices together with (S−1−v,0), (0,T−1), and the first, third and fifth vertices together with (S−1,0), (0,T−1−u). Each column sums to (S,T).

The new [integer arrays](SkewFiveSliverData.lean) have 20 scaled doubly stochastic blocks and 68 shared triangles. The search used the support suggested by the earlier two-column geometry. All weights for this chart were computed anew. A numerical linear program proposed a support. Integer elimination supplied the polynomial identities. The Lean kernel checks the relevant nonnegativity, equal row and column sums, determinant identities, triangle aggregation and the signed cancellations on 30 edges. The proof uses [common barycentric interpolation](BirkhoffShared.lean) following [Grunspan's quadrilateral method](https://zenodo.org/records/25563853). No optimizer verdict enters the theorem.

## Reproduction

Use `bash verify.sh cuts.modules` in the [documented environment](README.md#reproduction) for the 261-module list. See the [strip audit](SkewFiveSliverAudit.lean) and [full family audit](SkewFiveGlobalAudit.lean). The incremental verification checked five new modules against 256 source-hash-matched published imports. No priority or platform acceptance is claimed.
