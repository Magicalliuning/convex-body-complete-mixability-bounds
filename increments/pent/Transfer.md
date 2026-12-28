# Five copies by changing two entries of a column

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. The hypotheses, conclusions and reproducibility details in the [main note](README.md) apply here. This construction builds on the common barycentric tables of [Grunspan v2](https://zenodo.org/records/25563853) and an earlier two-entry exchange by the author.

Let A,B,C,D,X be the vertices in counterclockwise order. Write [UVW] for the signed doubled area. Choose S in the pentagon and p,q in [0,1] with

    X = pA + qD + (1−p−q)S,     [ABS] ≠ 0,     [CDS] ≠ 0.

The test in [Further.lean](Further.lean) requires no centroid calculation. Write r = [ADX]. For fixed S,p,q the remaining test is linear feasibility. Choose real t,hA,hB,hC,hD and L. Form the following ten numbers, as in [Split.weights](Distribution.lean).

    AB = (hD+hC)[ABS] − r        BC = (hD+hA)[BCS] − (p+q)r
    CD = (hA+hB)[CDS] − r        DA = (hB+hC)[DAS]
    AC = (hB−hD)[ACS]            BD = (hC−hA)[BDS]
    oA = (t−hA)[BCD] − (1−q)r    oB = (1−t−hB)[ACD]
    oC = (t−hC)[ABD]             oD = (1−t−hD)[ABC] − (1−p)r

Require all ten numbers to be nonnegative. The sum of the six pair weights must equal 3L. For each of the four letters, the sum of its three incident pair weights must equal L plus its omission weight. Then the normalized area law is five-completely mixable. Failure of feasibility has no converse implication.

## Why the test works

Set the prescribed sum to A+B+C+D+S. Up to a common positive normalization, let R be the symmetrized integral of a dual test function over a triangle in simplex coordinates. Replace one column with X, (1−p)A+pS, (1−q)D+qS, C, B. This preserves its sum. Four choices of the two other columns and two segment subdivisions give the inequality in [Frame.exchange](Move.lean)

    R(ADX) + R(ABS) + R(CDS) + (1−p)R(ABC)
      + (1−q)R(BCD) + (p+q)R(BCS) ≥ 0.

Multiply this by r. The exact residual integral equals the sum using the above ten weights. The pair weights multiply triangles with apex S. An omission weight multiplies the triangle in ABCD missing that vertex. The identity follows by changing the diagonal in ABCD and splitting each of its four triangles at S with signed areas. Coefficients of the intermediate identities may have either sign.

The vertex potentials from [get_rates](Rates.lean) apply to the five entries A,B,C,D,S. The incidence conditions give each entry total coefficient 3L in the residual expression. The five potentials sum to zero, so the residual is nonnegative. Duality gives a joint probability measure, and the marginal integrals force the prescribed sum to equal five times the area centroid.

## Exact witness

[Unequal.lean](Unequal.lean) proves the extreme-point count, nonempty interior, centroid, inequality of the two centroids, the linear certificate and the five-copy conclusion in the upstream predicate.

    A = (0,2)    B = (−4,1)    C = (0,0)    D = (3,0)    X = (2,1)
    S = (0,4/3)    p = 5/6    q = 2/3    L = 2
    t = 1/6    hA = hC = 0    hB = hD = 19/28

The area centroid is (−1/5,13/15). The vertex mean is (1/5,4/5). The BC weight is 89/42, exceeding L. In the earlier four-omission construction the corresponding requirement was BC ≤ L for these parameters. The failure of that single inequality is checked by `Sample.prior_debit_negative`. This comparison concerns the displayed frame only.
