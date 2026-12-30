# Finite arithmetic choices for all five boundary columns

Liuning Peng (Magicalliuning), with OpenAI Codex assistance in mathematical research, formalization and verification. December 2026.

For an ordered strictly convex vertex list of a planar pentagon, the [five-column test](Inscribed.md) previously required selecting extra points from the boundary. The following construction gives a finite list using only arithmetic on the input vertices. Its choice of positions need not exhaust all possible boundary columns. One infeasible linear system from the list suffices for the corresponding count.

## Why ten pairs suffice

For q in the pentagon P, consider the compact set of all x on the boundary for which y = 2q − x is also on the boundary. [The boundary midpoint lemma](RimPair.lean) shows that this set is nonempty. Maximize the sum of the squares of the coordinates of x on it.

If every side through x were parallel to every side through y, every tight determinant inequality at either point would be constant along one common nonzero direction. The remaining inequalities are strictly positive and stay positive for sufficiently small motions. Thus one could move x and y in opposite directions by either sign of a small amount. The average of the two new squared norms of x exceeds its old squared norm, a contradiction. This also treats coincident points and parallel sides. See [the determinant inequalities](RimSides.lean) and [the maximality argument](RimIntersection.lean).

Choose a transverse pair of sides i < j, swapping x and y if needed. With vᵢ the starting vertex and dᵢ the directed side vector, compute

    x = vᵢ + det(2q − vᵢ − vⱼ, dⱼ) / det(dᵢ, dⱼ) · dᵢ
    y = 2q − x.

[The pair test](RimPick.lean) rejects zero denominators and any point violating one of the five side inequalities. At least one of the ten choices survives for every q.

## Finite columns and linear systems

Let g be the area centroid calculated by the triangle fan formula. For each anchor a, start with m = n − 1 and q = (ng − a)/m. This q lies in P by the centroid inclusion. If m = 2, use the pair directly. Otherwise emit one endpoint x, name the other z, and continue with m − 1 points of average

    q' = ((m − 2)q + z)/(m − 1).

This average lies in P and x + (m − 1)q' = mq. [The recursion](RimEntries.lean) gives 10, 200 and 4000 codes per anchor for n = 3, 4 and 5 respectively, counting rejected and repeated choices. Each vertex has at least one valid code. Each valid code produces a column of boundary points with sum ng.

[The finite test](RimFinite.lean) chooses five valid codes and a legal pair of pins, then asks whether the linear conditions in [`Bad`](RimCriterion.lean) are infeasible. Thus the remaining search for sites is discrete, with the unknown real values of G confined to finite linear feasibility. The theorem `solve_of_arrays` gives a sufficient condition for all counts on all pentagons. It still requires success of all three tests for every counterclockwise vertex list. The converse from mixability to success of a test is not claimed.

## How to keep exact counterexamples

[The grid results](RimGrid.lean) use the existing normalized four-parameter family. At a fixed short count discard every grid point passing its finite column test. A genuine separating integer certificate at that count could never be discarded. Consequently failure of the full pentagon statement is equivalent to finding **one** retained point at some level m with the [bounded integer certificate](DyadicWitness.lean). There is also an equivalent lower bound on the density of such certified failures. A retained point without that certificate does not refute mixability.

A separate sufficient condition is that for each short count and each positive integer K, some grid denominator N ≥ K has fewer than ⌊N/K⌋⁴ retained strict sites. No cutoff on m or proof of this sparsity is supplied.

## Source and reproduction

The question is the pentagon case of [Wang's Open Problem 5](https://arxiv.org/abs/1411.6190). The search for boundary triples is related to the concluding discussion of [Grunspan's version 2 on quadrilaterals](https://zenodo.org/records/25563853). The reduction uses the earlier signed triangle tests in this repository. No claim of priority or platform acceptance is made.

Use `bash verify.sh rim.modules` in the [documented environment](README.md#reproduction) to rebuild the 114-module dependency list including [the finite tests](RimFiniteAudit.lean), [the five-column checks](RimCriterionAudit.lean) and [the grid equivalences](RimGridAudit.lean). The incremental check recompiled the new files with the published dependency sources matched by hash. The signatures and axiom reports are in [checks.txt](checks.txt).
