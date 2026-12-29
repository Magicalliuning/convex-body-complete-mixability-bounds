# Two successive reflections in the five-copy problem

Liuning Peng (Magicalliuning) with OpenAI Codex assistance. This is a sufficient condition and a restriction on possible counterexamples. Its uniform geometric premise remains open. The proof starts from the author's [contact and reflection results](https://github.com/Magicalliuning/math-research-supplements/tree/1ff6e3f47e52187baa0f4f1d4df28324b80c1e67/increments/geom), especially Contact, FreeVertices, Obstruction, Reflection and Packing. The present files specialize the normalization to the original pentagon problem and use both ends of each reflected pair in a sequence of deletions.

## An area calculation

Write P for a full-dimensional compact convex pentagon, g for its area centroid and |·| for area. For a point sum s define

    D(R,s) = R ∩ (s−R).

For two sums s,t let I = D(P,s) ∩ D(P,t). First take all the pairs x, s−x in P. Remove their entire domain. From what remains, take all pairs x, t−x. The total area used equals

    J(s,t) = |D(P,s)| + |D(P,t)| − 2|I| + |D(I,t)|.

In the second step the forbidden points are those in I or in t−I. Their intersection accounts for the last term. The order matters. In particular J(s,s) is just |D(P,s)|. [PCompute.lean](PCompute.lean) verifies the identity including nonconvex remainders.

## Nine comparisons for a fixed contact configuration

Take any a,b,c in P and 0 ≤ u ≤ v ≤ w with u+v+w=1 and ua+vb+wc=g. Use T(x,y,z) = 5g−x−y−z. The following table specifies three possible lists of sums, together with coefficients that put 2g in their convex hull.

| Range | Prefixes defining the three sums | Coefficients |
|---|---|---|
| v ≥ 1/3 | abc, bbc, cbc | 3u, 3v−1, 3w−1 |
| w ≥ 2/3 | acc, bcc, ccc | 3u, 3v, 3w−2 |
| v ≤ 1/3 and w ≤ 2/3 | bcc, acc, abc | 1−3u, 1−3v, 2−3w |

The [rounding lemma](PRound.lean) chooses an applicable line. For a sufficient test one may use any line with 2g in the convex hull of its sums. If for every contact configuration **each such line** contains two sums s,t with 5J(s,t) ≥ 2|P|, then the five-copy law exists. One can also reason directly with the failure implication, under which all choices of contact prefixes must have small scores. No claim is made that numerical sampling settles the geometric inequality.

## Why failure gives all the strict upper bounds

If the five-copy law fails, continuous duality and an affine correction give a continuous nonnegative function f with zeros at a,b,c as above, and a number M > 0 such that

    5 ∫_P f < M |P|,      Σᵢ f(xᵢ) ≥ M whenever Σᵢ xᵢ = 5g and all xᵢ lie in P.

The three points may coincide. The underlying contact set has at most three elements. See [PContact.lean](PContact.lean) and [PGap.lean](PGap.lean). For a triple of contacts, the two remaining points must contribute at least M. Each reflection preserves area on its available domain. Integrating and adding over disjoint successive domains therefore charges at least M/2 per unit area used. [PLens.lean](PLens.lean) proves that there is a **common strict upper bound below 2|P|/5** on the area used by any finite sequence of such steps.

[The five-copy obstruction](PThree.lean) follows by taking sequences of length two. A failure forces a contact configuration and an enclosing list with 5J(s,t) < 2|P| for every ordered pair in that list, including repetitions. This necessary condition by itself cannot certify nonmixability. The final equivalence retains the previous geometric exclusions for the same shape and the same copy count.
