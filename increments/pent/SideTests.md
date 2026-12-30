# Finite side tests with one or two numbers per knot

Liuning Peng (Magicalliuning) with OpenAI Codex assistance in the mathematical work, exploration, Lean formalization and verification. December 2026.

The target is the [pentagon case](Statement.lean) of [Wang's question](https://doi.org/10.1214/14-PS250). Throughout, p is a counterclockwise list centered at its area centroid. The two uses of side prices below have different quantifiers.

## One shape

Fix any positive count n. By [the linear-image criterion](MovingSides.md), a failure on p supplies a continuous price F with a strictly positive uniform gap on all zero-sum tuples, negative integral, and vanishing first variation under every linear velocity about the centroid.

Parametrize one side by q(t)=(1−t)a+tb. Write T(r,s,t) for the reference simplex integral of F on q(r),q(s),q(t). The repeated-vertex values make sense by the same integral. Set

    H(t) = t² T(0,0,t),      D(t) = t (T(0,0,t)+T(0,t,t)).

H(0)=D(0)=0. The values at 1 give the two endpoint terms H(1) and D(1)−H(1) for the [linear motion](OrbitSides.lean). For three distinct parameters the value of T is

    ((t−s) H(r) − (t−r) H(s) + (s−r) H(t)) / ((s−r)(t−s)(t−r)).

For two coincident parameters use

    T(s,s,t) = (H(t)−H(s)−(t−s)D(s)) / (t−s)².

See [the subdivision identities](SideJet.lean) and [the linear expressions](SideRows.lean). The proof of these divided differences uses no differentiability of F.

Choose triples of zero-sum columns of length n. In each of the n rows choose a side and three parameters on its line, with at least two parameters different. The sum of the row expressions is strictly positive for the price above. A finite family involves at most two unknowns per site on each side, even when sites coincide in different columns.

[fixed_of_weights and FixedSideTest.published](OrbitSides.lean) show it suffices to combine these sums with nonnegative coefficients, at least one positive, so the result is the endpoint expression for one common linear motion. The combination must work for all formal knot values with H(0)=D(0)=0. Such a certificate proves the original predicate on that very pentagon.

## Two columns per segment

Take two zero-sum columns joined row by row along sides. Each coordinate must move. The two opposite repetitions give

    T(s,s,t)+T(s,t,t) = (D(t)−D(s))/(t−s).

For the identity motion the target becomes Σᵢ det(pᵢ,pᵢ₊₁) Dᵢ(1). Thus it suffices to cancel all internal knot coefficients of D and realize those five endpoint coefficients. This has only one unknown per knot. See [segment_certificate](ConeSegments.lean).

[OrbitIncidence](OrbitIncidence.lean) and [OrbitVerify](OrbitVerify.lean) permit ordinary triangles and endpoint repetitions in the same certificate. The criterion groups equivalent triangles before comparing their total weight with the determinant times a signed coefficient.

## The entire family

For each fixed n ≥ 3, complete mixability for **all** pentagons is equivalent to the following relaxed assertion for all centered pentagons. Some zero-sum probability law supported on that pentagon has its pooled marginals equal to a nonnegative multiple of area plus arbitrary nonnegative affine side densities. This time the ten endpoint coefficients can be chosen independently. See [mixture_iff and mixtures_iff_all](EdgeEquivalent.lean).

In the converse, global minimization may change the shape. At the selected strict pentagon a failure forces H(1)=D(1)=0 on every side. [SideCriterion](SideCriterion.lean) gives the resulting simpler finite tests. They can be combined with the finite simplex tables in [StrictObstruction](StrictObstruction.md). An infeasible price system at a single shape for the independent endpoint version only excludes that shape as an extremal witness.

These results leave open the construction of certificates covering all short counts on all shapes. Unsuccessful searches do not yield a counterexample. See the audits for [side prices](SideCriterionAudit.lean), [linear motion](OrbitSidesAudit.lean), [segments](ConeSegmentsAudit.lean) and [combined certificates](OrbitVerifyAudit.lean), and the [replay instructions](README.md#reproduction). The staged build covered 12 modules and 194 source-hash-matched published imports. Successful clean-build prefixes were verified before reuse. No priority or platform acceptance is claimed.
