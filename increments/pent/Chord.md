# Parallel chords in a band around the area centroid

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. December 2026.

## Geometric statement

Let P be a compact convex pentagon with interior and exactly five extreme points. Fix any nonzero direction. Use coordinates p = g + xr + ys, where g is the area centroid, r is a positive multiple of the chosen direction, the central chord has length 1 in x coordinates and det(r,s) equals the area of P. This makes the area of the coordinate domain 1. [CentroidChord.lean](CentroidChord.lean) proves existence of such coordinates. If the central chord runs from −L to R then L+R=1 and both L and R are at most 2/3.

Write w(y) for the length in x of the section at height y. Let U be the proportion of the area on the positive side and V that on the negative side. For 0 ≤ t ≤ 3/8 the following hold.

    w(t)  ≥ 1 − t/(2U) ≥ 1 − 9t/8,
    w(−t) ≥ 1 − t/(2V) ≥ 1 − 9t/8,
    w(t) + w(−t) ≥ 2 − 81t/40.

The statement in Lean is [parallel_chords](CentroidChord.lean), with the side-dependent bounds in [Balanced.profile](ShortBand.lean). The proof also works at the abstract level of two concave width profiles with the hypotheses stated in [LineProfile.lean](LineProfile.lean).

The motivation is to match the sections at t and −t using a finite list of allowed reflection sums on a centroid chord. This result supplies lower bounds for their lengths. It leaves the matching and complete-mixability questions separate.

## Derivation

[FibreIntegral.lean](FibreIntegral.lean) and [SliceBalance.lean](SliceBalance.lean) transport area and first moments by an affine change of variables and Fubini. Write f(t)=w(t), h(t)=w(−t) for nonnegative t. They have equal first moments, start at 1 and are concave between positive values. An exterior value is zero.

* Concavity across the central section gives f(t) ≤ 1+t/(2V). Otherwise h would be bounded above by a truncated decreasing line with integral less than V.
* On the positive side the first moment is at most 2U²/3. Compare with the triangular profile of mass U starting at 1 and ending at 2U. The difference changes sign at most once from positive to negative. The previous upper bound on h gives U V − ∫ t h(t) dt ≤ 7U²/12 by integrating (U−t)(1+t/(2U)) up to U. Equality of first moments implies U ≥ 4/9. Interchange sides for V. This is an independent Lean derivation of the planar case of the classical Grünbaum inequality. See [SideMoment.lean](SideMoment.lean) and, for wider context, [a functional extension](https://arxiv.org/abs/2404.08319).
* Put q=1/(2V). If t+qt²/2 < U then f is positive somewhere beyond t. For t>0, suppose p=(1−f(t))/t > 1/(2U). A supporting line with slope −r at t has r ≥ p. It meets 1+qx at c=(r−p)t/(r+q), with 0 ≤ c ≤ t. Integrate the latter upper bound up to c and the positive part of the supporting line thereafter. This gives 2rU ≤ 1+(r−p)(2t+qt²), contradicting the two strict assumptions.
* The condition t+qt²/2 < U holds up to 3/8 because UV ≥ 20/81 and V ≤ 5/9. Adding the two straight-line bounds and using the same product estimate gives the claimed sum.

See [ChordAudit.lean](ChordAudit.lean) and the [replay instructions](README.md#reproduction). No priority or external acceptance is claimed.
