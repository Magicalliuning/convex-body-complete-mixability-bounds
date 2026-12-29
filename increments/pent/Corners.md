# Upper bounds on the area of a contact triangle

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. December 2026.

For the normalized area law of a compact convex pentagon P with interior and exactly five extreme points, let g be the area centroid. A failure yields contact points a,b,c spanning g convexly, with ordered weights u ≤ v ≤ w. Write T for their triangle.

* For **four copies** one must have |T| < 11|P|/12. If u ≥ 1/4, set (r,s,t)=(4u−1,4v−1,4w−1). Then 4(rs+st+tr)|T| < |P|.
* For **five copies** one must have |T| < 60|P|/73. If u ≥ 1/5 and w ≥ 2/5, set (r,s,t)=(5u−1,5v−1,5w−2). Then 5(rs+st+tr)|T| < |P|. The [previous lower area and weight bounds](ContactBounds.md) hold simultaneously.

[AreaResidual.lean](AreaResidual.lean) combines the assertions for a single contact configuration and gives the all-count equivalence and the same-pentagon failure implication in both directions. The restrictions alone do not witness a failure.

## Three simultaneous reflections

Suppose r,s,t are nonnegative and sum to 1. Put z=ra+sb+tc. Assume the remaining pair sums a+z, b+z, c+z can each be realized using n−2 contacts. In T, the set with b-coordinate at most s and c-coordinate at most t is a parallelogram at a, invariant under reflection with sum a+z. Its area is 2st|T|. Cyclically the other two areas are 2tr|T| and 2rs|T|. Two distinct pieces meet only at z when T is nondegenerate, since all three coordinates would be bounded above by r,s,t. Thus unit weights are simultaneously admissible. [TriPack](TriPack.lean) and [CornerBudget](CornerBudget.lean) formalize the construction and the [pointwise budget](Weights.md) gives the strict inequality. A degenerate T gives zero area directly.

For four copies use the prefixes bc, ac, ab. For five copies use bcc, acc, abc. The indicated formulas ensure that each remaining pair has the required sum.

## Why the area bounds are unconditional in their respective branches

Write V=|P|, B=|T|, D=V−B. For a nondegenerate T, [OutsideMean](OutsideMean.lean) gives p in P with

    3Vg = B(a+b+c) + 3Dp.

If D is positive use the centroid of the complement. The null case is included.

For four copies let ξ be the affine coordinate of p at a. If ξ is negative, the triangle pbc has area −ξB and lies across the line bc from T. Its interior is disjoint from T. Thus Bξ ≥ −D in either sign case. The centroid identity gives 3Vu = B+3Dξ. If B ≥ 11V/12 then D ≤ B/11 and u ≥ 59/198. The same lower bound holds for v and w. Therefore each of r,s,t is at least 19/99, implying rs+st+tr ≥ 3/11. This contradicts the strict four-copy inequality. See [AreaWeights](AreaWeights.lean).

For five copies B ≥ 60V/73 would give 3D/B ≤ 13/20. The sum left by abc equals 2g+(3D/B)(p−g), so lies in the excluded [offset region](Offset.md). See [AreaCeiling](AreaCeiling.lean).

The results are necessary restrictions on the unresolved branches. See [AreaAudit](AreaAudit.lean) and the [replay instructions](README.md#reproduction).
