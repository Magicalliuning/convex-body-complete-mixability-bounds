# A common area inequality for three, four and five copies

Liuning Peng (Magicalliuning) with OpenAI Codex assistance, December 2026. This extends the [whole-domain packing estimate](https://github.com/Magicalliuning/math-research-supplements/blob/30199c6b8612/increments/geom/src/Packing.lean) to measurable weights on oriented pairs. The geometric data test below concerns a particular method for proving complete mixability.

## Inequality

Let P be a compact convex pentagon with nonempty interior and exactly five extreme points, and let g be the area centroid. Put n=k+2. Given a contact set A, choose any finite family of length-k prefixes from A with repetition. Write sᵢ=ng−Σpᵢ for the remaining pair sum of prefix i, and Dᵢ=P∩(sᵢ−P).

Assign measurable weights 0 ≤ wᵢ(x) ≤ 2, zero outside Dᵢ. Require

    Σᵢ ( wᵢ(x) + wᵢ(sᵢ−x) ) ≤ 2     for almost every x in P.

If F is a normalized separating cost with threshold M>0 and zeros at A, then

    M Σᵢ ∫_P wᵢ ≤ 2 ∫_P F.

Indeed, on Dᵢ the costs F(x)+F(sᵢ−x) sum to at least M. Multiply by wᵢ(x), integrate, change variables by reflection in the second term and use the pointwise bound. See [PointWeights.lean](PointWeights.lean). The two ends may carry different weights.

**Sufficient condition.** If for every affinely independent contact set A of at most three points in P spanning g convexly, some such family has total weight at least 2|P|/n, then the law is n-completely mixable. Two successive deletions are included by putting unit weights on the two disjoint matched regions. See [recover_pair and Good.published](JointBudget.lean).

**Necessary condition for failure.** A single contact set admits a common strict upper bound below 2|P|/n for every finite admissible family. [joint_reduction](JointBudget.lean) gives the exact all-count reduction with k=1,2,3 on this residual class. The sufficient condition itself has no asserted converse.

## Why individual areas do not decide the two-step test

Take the unit square cut by x+y ≤ 3/2. Its area is 7/8 and g=(19/42,19/42). Take contacts

    a=(169,106)/252,    b=(106,232)/252,    c=(106,43)/252.

They are affinely independent and the barycentric weights of g are (8,21,34)/63. With five copies, the prefixes aaa, aab and bbc give the following reflection sums and domains.

| Prefix | Pair sum | Domain |
|---|---|---|
| aaa | (1/4,1) | [0,1/4] × [0,1] |
| aab | (1/2,1/2) | [0,1/2] × [0,1/2] |
| bbc | (1,1/4) | [0,1] × [0,1/4] |

All three domains have area 1/4. Keeping the first prefix aaa fixed, the two-step matched area is 1/4 with aab and 3/8 with bbc. They lie on opposite sides of the required 7/20. This excludes every classifier of the two-step threshold using only the two domain areas, even at a fixed pentagon and contact triangle. See [CutSquare](CutSquare.lean) and [no_local_rule](SameAreas.lean). These are legitimate geometric contacts. No separating function is asserted for this example.

## Scope and sources

The comparison keeps summary statistics fixed while changing a joint event, motivated by tests of the scope of the [finite protocol interface](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean). The [mean-width result](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/379.md) concerns tensor prices on specified charts. The [logarithmic Brunn–Minkowski result](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/091.md) concerns logarithmic combinations of origin-symmetric bodies. The [radial classification](https://github.com/Magicalliuning/math-research-supplements/blob/30199c6b8612/increments/geom/src/GaugePerimeter.lean) imposes an additional radial constraint. None of these theorems is used as a coupling theorem or as a Lean dependency here.

A finite search suggested the coordinates. All equalities and strict comparisons are checked by Lean. See [WeightsAudit](WeightsAudit.lean) and the [replay instructions](README.md#reproduction).
