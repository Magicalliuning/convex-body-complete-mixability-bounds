# Three copies can mix even when all contact-pair weights fall short

Liuning Peng (Magicalliuning) with OpenAI Codex assistance. December 2026. This is a limitation of the [weighted area criterion](Weights.md). The example satisfies the complete mixability assertion itself.

## A uniform upper bound on the weights

For a prescribed contact set A and k=n−2, suppose a measurable U inside P contains every admissible domain P∩(s−P), where s is obtained by using a prefix of k elements of A. Then every admissible finite family of measurable pair weights satisfies

    Σᵢ ∫_P wᵢ ≤ |U|.

Indeed each weight and its reflection have the same integral and both vanish outside U. Integrating the load bound therefore gives twice the displayed inequality. [SupportCap.lean](SupportCap.lean) makes this argument independent of the number of prefixes, the use of repetitions and the dependence of each weight on position.

## A pentagon with both conclusions verified

Take the convex hull of a=(0,2), b=(−4,1), c=(0,0), d=(3,0) and x=(2,1). It has area 15/2 and centroid g=(−1/5,13/15). The previous [explicit certificate](ThreeExample.lean) proves complete mixability for **every integer n ≥ 3** on this pentagon. For the three-copy pairing test take A={a,b,d}, whose elements are affinely independent with centroid weights (43,57,65)/165.

Here every prefix consists of just one contact. For each of the three remaining sums s, choose two affine forms nonnegative on the pentagon. If z and s−z both lie in the pentagon, then for either form L we have 0 ≤ L(z) ≤ L(s)+L(0). This bounds the overlap area by the rectangle area in the new coordinates divided by the absolute determinant. [StripCap.lean](StripCap.lean) checks this step.

| Prefix | Remaining sum | Two forms at (u,v) | Absolute determinant | Overlap upper bound |
|---|---|---|---|---|
| a | (−3/5,3/5) | u+4v and v | 1 | 27/25 |
| b | (17/5,8/5) | 3−u−v and 4−u−2v | 1 | 7/5 |
| d | (−18/5,13/5) | 8+u−4v and u+4v | 8 | 17/10 |

The union of all three domains has area at most 209/50, strictly below the required 2|P|/3=5. Thus the universal sufficient criterion with two free coordinates fails on this example even with arbitrary admissible pointwise weights. [PairLimit.strict_limit](PairLimit.lean) combines this failure with the original all-count positive result. [LimitAudit.lean](LimitAudit.lean) checks the transitive axioms of the joint conclusion.

In the terminology of the [merged reduction R2](https://github.com/lefttosolve2/open-math-agents/blob/3ddbc7eb3b257b9589d4b2b32de9020ccac10148/reductions/finance-convex-body-complete-mixability.R2.lean), these three contacts meet the small-overlap condition for the full-size planar branch. The example has an exact joint law, so it supplies no counterexample to the relaxed-law hypothesis in that reduction.

This does not bound methods using more free coordinates, additional information about a separating cost, or other couplings. It also leaves open the four- and five-copy versions of the weighted criterion. See the [replay instructions](README.md#reproduction).
