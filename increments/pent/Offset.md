# Reflection overlap away from the centroid

Liuning Peng (Magicalliuning), with OpenAI Codex assistance, December 2026. This is a geometric result and a restriction on failures of four- and five-fold complete mixability. The arbitrary-pentagon question remains open here.

## The estimate

Let P be any compact convex pentagon with nonempty interior and exactly five extreme points. Let g denote its area centroid, |·| area and D(P,s) the set of p in P such that s−p also lies in P. The center of the reflection is s/2.

For **every** x in P, including boundary points, [half_area and outward](OffsetLens.lean) give

    |D(P,(3g+x)/2)| ≥ |P|/2,
    |D(P,(2−t)g + tx)| ≥ 2(2−t)² |P|/9      for 1/2 ≤ t ≤ 2.

In particular every center in g + (P−g)/4 retains at least half the area. For comparison, the classical centroid reflection question is treated in [Stewart, Pacific J. Math. 8 (1958)](https://msp.org/pjm/1958/8-2/pjm-v8-n2-p12-s.pdf). D(P,2z) is the unit Macbeath region at z. No priority claim is intended.

## Proof

1. Start with a marked vertex a. Its neighbors are b and e in the counterclockwise list a,b,c,d,e. Put H(p)=det(e−b,p−b). Slide a parallel to e−b, holding H(a) fixed, first until b flattens and then in the opposite direction until e flattens. The original a is a convex combination of these two positions. Both flattened polygons have the same doubled area as P. The formulas also allow c=d, which gives the quadrilateral step.
2. Let U,V,W be the doubled areas of abc, acd, ade and T=U+V+W. Use the point m obtained by averaging the points (U/T)b+(1−U/T)d and (W/T)e+(1−W/T)c. The fan formula gives a+2m=3g for the original pentagon. In the slide T stays fixed, m varies affinely, and H(m) stays fixed. At an endpoint the zero term of the fan can simply be dropped. [FanPoint](FanPoint.lean) and [SlideStep](SlideStep.lean) check these identities and the signs at the endpoints.
3. The domain D(P,a+m) contains a and m. All of P lies at or below H(a), so the reflection forces H(p) ≥ H(m) in D. Its projected interval is exactly [H(m),H(a)] at both ends of the slide. This matters because cutting off a negative interval length at zero could otherwise invalidate a concavity argument.
4. At heights at most zero the body is fixed. At greater heights it translates by the displacement of a times H(p)/H(a). Thus taking convex combinations of points of the same height from the two endpoint domains stays in the intermediate domain, for both points of each reflected pair. Integrate the resulting inequality on interval lengths. See [Ear](Ear.lean), [SlideLens](SlideLens.lean) and [SliceArea](SliceArea.lean).
5. Apply the slide twice. In a triangle abe the parallelogram with vertices a and the three side midpoints has half the area and is preserved by reflection about the midpoint of a and (b+e)/2. [BaseLens](BaseLens.lean) and [VertexLens](VertexLens.lean) then give the estimate at all five vertices.
6. For two positive-area compact convex domains of widths h and k in one fixed direction, normalize the heights separately to [0,1]. The convex combination with coefficients u,v has area at least (uh+vk)(u|A|/h+v|B|/k), hence at least the smaller input area. [Width](Width.lean) proves this form of the planar Brunn–Minkowski comparison directly by integration. Consequently the reflection sums attaining a positive area threshold form a convex set. This extends the estimate from the vertices to all x. Contracting the domain towards x by the factor (4−2t)/3 gives the second estimate.

## Consequence for complete mixability

Take n=k+2. If the uniform law fails to admit a constant-sum coupling, the same contact set A as in the [two-reflection reduction](Reflections.md) must obey the following restriction. For every k-term list p from A, allowing repetitions, set s=ng−Σp. Then

    s ∉ (2−t)g + tP      whenever 1/2 ≤ t ≤ 2 and n(2−t)² ≥ 9.

Indeed failure requires n|D(P,s)| < 2|P|. For n=4 use t=1/2 and for n=5 one may use t=13/20. [OffsetTest](OffsetTest.lean) proves these implications for the original normalized-area predicate and gives the corresponding sufficient condition. There is no assumption about the shape of P beyond the stated pentagon hypotheses. A contact configuration avoiding these regions would still have to satisfy the other restrictions on failures. Existence of such a configuration alone does not yield a counterexample.

See the [replay instructions](README.md#reproduction) and [axiom checks](OffsetAudit.lean).
