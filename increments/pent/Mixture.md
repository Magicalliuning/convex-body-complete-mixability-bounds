# An explicit mixture at nine copies

Liuning Peng (Magicalliuning) with OpenAI Codex assistance in mathematical research, formalization and checking. December 2026.

Let P be a compact convex pentagon with interior and exactly five extreme points. Write U for normalized area on P. Let ν be any probability measure giving full mass to P and having mean equal to the area centroid of P. Then

    (35/36) U + (1/36) ν

is nine-completely mixable. One joint probability law has this mixture in every coordinate and has almost surely constant vector sum. This allows arbitrary atoms in ν under the support and mean hypotheses.

[`one_in_thirty_six`](NineMixture.lean) makes the application in the [earlier nine-copy note](Nine.md) explicit. It checks normalization, support, the vector integral and measure domination before invoking [`robust`](PentNine.lean). It adds a formal corollary at the same bound. See [the reproduction instructions](README.md#reproduction) and [the transitive axiom check](checks.txt).
