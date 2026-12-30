# Eleven or more copies on every convex pentagon

Liuning Peng (Magicalliuning), with OpenAI Codex assistance in exploration, formalization and verification. December 2026.

## Result

Let P be any compact convex subset of the Euclidean plane with nonempty interior and exactly five extreme points. For every integer n ≥ 11, the normalized area law of P admits a coupling with all n marginals equal to that law and with almost surely constant vector sum. [`eleven`](PentEleven.lean) returns the [original Left to Solve predicate](Statement.lean). No symmetry of P is assumed.

[The expanded theorem](Independent.lean) exhibits the exact quantifier order. One probability measure μ on n-tuples has all the normalized area marginals, and under that same μ the sum equals n times the area centroid almost surely.

## Odd numbers of remaining entries

Use the [contact normalization](PGap.lean) and write g for the centroid of P. A failure gives a nonnegative continuous cost f and M > 0. Every tuple of sum ng has total cost at least M, yet n times the integral of f on P is strictly less than M|P|. Three zeros a,b,c of f have g in their convex hull.

Use i,j,k copies of the zeros. Suppose the remaining m = 3+2r entries must sum to (m/2)s. The reflection region D = P ∩ (s−P) is compact, convex and symmetric about s/2. Translate it to the origin and apply the [symmetric integral test](PentSymmetricTest.lean), extracted from the author's [merged Open Math Agents proof #386539](https://github.com/lefttosolve2/open-math-agents/pull/386539) of the symmetric three-copy problem. This use requires no prior solution for P. See [Boulden](https://zenodo.org/records/25053084) for the symmetric problem.

For any x,y,z in D summing to 3s/2, append r copies of the pair (p,s−p). Do so in turn with p equal to x, y and z. Adding the three cost inequalities shows that the function

    F(x) = (3+r) f(x) + r f(s−x) − M

has nonnegative sum on every such triple. Its integral on D is therefore nonnegative. Reflection preserves area, giving M|D| ≤ m ∫_D f. As in [the even case](Twelve.md), this forces

    n |D| < m |P|.

See [`triple_integral`, `odd_cost` and `odd_bound`](PentOddReserve.lean).

## Two cases

Write g = ua+vb+wc, with nonnegative weights summing to one. Put q = n−18/5. Take the three floors of qu,qv,qw. They sum to at least n−6.

* If the sum is at least n−5, keep n−5 contact entries by decreasing counts as needed. The residual weights sum to 7/5. Normalize them to obtain x in P. For the five remaining entries use s = (36/25)g + (14/25)x. The [offset bound](Offset.md) gives |D|/|P| ≥ 288/625, and 11 · 288/625 > 5.
* If the sum is n−6, increase each floor by one. The excess weights now sum to 3/5. Normalize them to obtain x in P, and put y = (3g−x)/2 in P. The three remaining entries use s = (6/5)g + (4/5)y. The area fraction is at least 8/25, and 11 · 8/25 > 3.

Each case contradicts the strict inequality. This improves the [two-pair argument](Twelve.md). The short-count question for arbitrary pentagons remains open in this work.

## Reproduction

[PentElevenAudit.lean](PentElevenAudit.lean) checks the original signature and prints the axioms. See the [build instructions](README.md#reproduction) and [attribution](NOTICE). The incremental replay used Lean 4.33.1 and a fresh output directory with 91 source-hash-matched prior public imports. Both the even and odd reserve arguments were recompiled. An independent signature check was then compiled against those outputs. It verifies the same probability law, all its marginals, the value of the sum, and the specialization to eleven copies. No priority or platform acceptance is claimed for this extension.
