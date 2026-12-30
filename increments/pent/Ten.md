# Ten or more copies on every convex pentagon

Liuning Peng (Magicalliuning), with OpenAI Codex assistance in mathematical research, proof construction and verification. December 2026.

## Statement

Every compact convex set in the Euclidean plane with nonempty interior and exactly five extreme points has an n-completely mixable normalized area law for every integer n ≥ 10. The theorem asserts the existence of a single probability measure on n-tuples, with the required uniform law in every coordinate and an almost surely constant vector sum.

See [`at_least_ten`](PentTen.lean), the [signature audit](PentTenAudit.lean) and the [explicit joint-law theorem](TenJoint.lean). The [original problem](https://github.com/lefttosolve2/open-math-agents/blob/4b847f9761cab96a5527debb79e08d3e9ee8bcc1/statements/finance-convex-body-complete-mixability.lean) ranges over every dimension and every admissible count. The proof here uses the same three definitions and restricts the shape and count as stated. Counts 3, 4 and 5 still govern the all-count question for pentagons.

## The ten-copy step

Suppose a coupling fails. As in the [twelve-copy proof](Twelve.md), write g = ua+vb+wc for a convex combination of three zeros of the separating cost. Choose i,j,k copies of those points, leaving m = n−i−j−k ≥ 2 entries.

For any s with ia+jb+kc+(m/2)s = ng, [`cost_bound`](PentPrice.lean) forces n |P ∩ (s−P)| < m |P|. For even m, repeat a pair. For odd m, use the [triple integral argument](PentOddReserve.lean). The [offset estimate](Offset.md) rules out failure whenever

    s = (2−t)g + tz,     z in P,     1/2 ≤ t ≤ 2,     9m ≤ 2n(2−t)².

A sufficient test involves only linear inequalities in u,v,w. After a cyclic relabeling, take w > 0, X = ku−iw, Y = kv−jw and G(x) = max(x,−2x). It is enough that

    G(X) + G(Y) ≤ mtw/2.

Indeed the required vector (mtw/2)(z−g) equals X(a−g)+Y(b−g). Use a when X ≥ 0 and use (3g−a)/2 when X < 0. Both points lie in P by the [centroid inclusion](CentroidChord.lean). Do the same for b and Y, then spend any unused coefficient on g. This proves the inclusion by convexity. The test is sufficient. A failure of this test alone gives no counterexample.

For n = 10 take the following three choices, all with mt/2 = 5/4.

| Remaining entries m | t | Lower bound on area fraction | Required fraction |
|---|---|---|---|
| 3 | 5/6 | 49/162 | 3/10 |
| 4 | 5/8 | 121/288 | 4/10 |
| 5 | 1/2 | 1/2 | 5/10 |

[The finite proof](PentTen.lean) orders u ≤ v ≤ w and splits along linear inequalities. The 20 cases use 13 distinct choices of counts and pivot. Every branch checks its own positive denominator, integer counts, offset, area inequality and four linear inequalities for G. There is no positivity assumption on the two smaller weights. Equality in the last row is sufficient because failure forces strict inequality.

## Larger counts

The [previous theorem from eleven onward](Eleven.md) completes the range. It uses a three-copy integral test on a centrally symmetric reflection domain, adapted from the author's [Open Math Agents proof #386539](https://github.com/lefttosolve2/open-math-agents/pull/386539). The body P itself may be asymmetric. [Independent.lean](Independent.lean) records the expanded joint-law conclusion for that earlier range.

## Reproduction

[PentTenAudit.lean](PentTenAudit.lean) checks the statement and prints the axioms. See the [build instructions](README.md#reproduction) and [attribution](NOTICE). A clean Lean 4.33.1 replay built all 98 dependency modules through the eleven-copy proof and its expanded signature, followed by the four modules for the ten-copy result. Every source digest matched, and all 12 axiom reports for the extension used only propext, Classical.choice and Quot.sound. No priority or platform acceptance is claimed.

For the dependency closure of this result, from the pinned Mathlib checkout with PENT set to the absolute path of this directory, run

```sh
lake env bash "$PENT/verify.sh" ten.modules
```

The [shorter manifest](ten.modules) includes independent expanded joint-law checks for both ranges.
