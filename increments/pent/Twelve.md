# Twelve or more copies on every convex pentagon

Liuning Peng (Magicalliuning), with OpenAI Codex assistance in the argument, implementation and verification. December 2026.

## Statement

Let P be a compact convex subset of the Euclidean plane with nonempty interior and exactly five extreme points. For every integer n ≥ 12 there is one probability measure on Pⁿ with each marginal equal to normalized area on P and with almost surely constant vector sum. The sum is n times the area centroid g.

[Theorem `twelve`](PentTwelve.lean) uses the definitions of [Wang's Open Problem 5](https://arxiv.org/abs/1411.6190) as given in the [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/4b847f9761cab96a5527debb79e08d3e9ee8bcc1/statements/finance-convex-body-complete-mixability.lean), specialized to d = 2 and exactly five extreme points. This bound leaves the counts 3, 4 and 5 in the [short-count reduction](Statement.lean) open for arbitrary shapes.

## Proof

Suppose the coupling fails. The [contact argument](PGap.lean) gives a continuous nonnegative function f, a positive constant M and three points a, b, c in P where f vanishes. Repetitions are allowed. Their convex hull contains g. Every tuple in Pⁿ summing to ng has total cost at least M, while n times the integral of f over P is strictly smaller than M times the area of P.

Write D(s) for the points x in P with s−x in P. Take i, j, k copies of a, b, c and r copies of each endpoint of the pair (x, s−x). If

    i+j+k+2r = n,      ia+jb+kc+rs = ng,

then M ≤ r(f(x)+f(s−x)) throughout D(s). Reflection preserves area on D(s). Integrating and using nonnegativity gives the strict inequality

    n |D(s)| < 2r |P|.

This is [`repeat_bound`](PentReserve.lean). It allows exactly the same pair to be repeated. The [offset estimate](Offset.md) gives, for every z in P and 1/2 ≤ t ≤ 2,

    |D((2−t)g+tz)| ≥ 2(2−t)² |P| / 9.

Write g = ua+vb+wc, with nonnegative weights summing to one. Put q = n−5/2. Take the floors of qu, qv, qw. Their sum is at least n−5.

* If the sum is at least n−4, decrease some counts if necessary to obtain i+j+k = n−4. The numbers qu−i, qv−j, qw−k are nonnegative and sum to 3/2. Dividing them by 3/2 gives weights of a point x in P. Use r = 2 and s = (5/4)g + (3/4)x. The required tuple sum follows. The area fraction is at least 25/72, contradicting the strict bound since 12 · 25/72 ≥ 4.
* If the sum is n−5, add one to each floor. Now i+j+k = n−2 and the three excesses i−qu, j−qv, k−qw sum to 1/2. Doubling the excesses gives weights of a point x in P. The [centroid reflection inclusion](CentroidChord.lean) gives y = (3g−x)/2 in P. Take r = 1 and s = g+y. This time the area fraction is at least 2/9, and 12 · 2/9 ≥ 2.

Both contradictions are valid on the rounding boundaries. No parallelism, symmetry or generic-position assumption is used.

## Verification

The new Lean modules are [PentReserve](PentReserve.lean), [PentTwelve](PentTwelve.lean) and [PentTwelveAudit](PentTwelveAudit.lean). The audit checks the public signature and reports the axioms of the argument. The [replay instructions](README.md#reproduction) give the toolchain and full build command. The incremental check used a fresh output directory and source-hash-matched, previously compiled public imports. The source tree contains the full dependency closure.

The contact normalization and offset estimate build on this project's earlier work. See also [Shmalo](https://zenodo.org/records/25308811) for a dimension-dependent bound on general convex bodies. No priority or independent platform acceptance is claimed.
