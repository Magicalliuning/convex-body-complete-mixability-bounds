# Pair tables for exact grid refutations

Liuning Peng (Magicalliuning), with OpenAI Codex assistance in the mathematics, implementation and verification. December 2026.

This strengthens the [bounded integer witness](Height.md) and [single-level search](DyadicWitness.lean) for the pentagon case of [Wang's Open Problem 5](https://arxiv.org/abs/1411.6190). The new verification uses quadratically many pointwise constraints in the number of tile labels at a fixed shape and level, including for five copies. The search over levels is still unbounded.

## Finite input

Use [the normalized four-parameter family](Grid.md), with a strict shape z, area centroid g and a copy count n in {3,4,5}. At level m write D = 2^m. The three fan triangles are each divided into 4^m tiles. There are N = 3D² labels. Attach an integer wᵢ between −m and m to each label. As before, require the sum of wᵢ weighted by the doubled area of the parent fan triangle to be strictly negative. All subdivisions have the same depth.

Round the two coordinates of D times the [tile representative](MeshFan.lean) by taking the floor after adding 1/2. Write bᵢ for the resulting integer vector. A lattice sum s is **near** when

    ‖s / D − ng‖ ≤ 7n / D.

This comparison uses squared Euclidean distance. On rational grid inputs all coordinates, areas, floors and comparisons are rational or integral.

## The two tables

Let A be the set of distinct bᵢ+bⱼ and let B be the set of distinct u+v for u,v in A. Use integer prices p on A and q on B with

    |p(u)| ≤ 2m,           |q(t)| ≤ 4m,
    p(bᵢ+bⱼ) ≤ wᵢ+wⱼ,     q(u+v) ≤ p(u)+p(v).

Repetitions are allowed. Apply the single row for n.

| Count | Final inequality |
|---|---|
| 3 | p(u)+wᵢ ≥ 0 whenever u+bᵢ is near |
| 4 | p(u)+p(v) ≥ 0 whenever u+v is near |
| 5 | q(t)+wᵢ ≥ 0 whenever t+bᵢ is near |

[BucketPairs.lean](BucketPairs.lean) verifies both directions. Every passing pair of tables proves the required lower bound on every near tuple. Conversely, take minima over equal lattice sums in the first table and then the second. Each minimum is attained. Substitution of attaining indices proves the final inequalities. Thus canonical tables can be formed by two successive passes over ordered pairs.

[BucketSizes.lean](BucketSizes.lean) proves |A| ≤ (4D+1)² and |B| ≤ (8D+1)². Each is bounded by a constant times N. The two construction passes compare N² and |A|² pairs. The final check compares at most |A|N, |A|² or |B|N entries respectively. These counts concern the inequalities at one shape and level for given weights. They do not estimate the work needed to find weights or to solve all shapes.

## Why the rounding is sound

The former witness requires nonnegative weight sums at unrounded distances up to 8n/D. Rounding alters a sum by at most n/D, so every former witness passes the new check. Conversely, a passing check forces nonnegative sums at unrounded distances up to 6n/D. The normalized vertices have norm at most 3/2. Each fan triangle has diameter at most 3 and subdivision halves the diameter bound at every step, so the continuous extension in [MeshDual.lean](MeshDual.lean) works with tile radius 3/D. That proves a genuine failure. See [BucketBound.lean](BucketBound.lean) and [BucketRound.lean](BucketRound.lean).

The old and new tests need not agree for a particular weight vector at a particular depth. The verified implications suffice for all the following equivalences in [BucketExact.lean](BucketExact.lean).

* For a fixed strict shape and fixed short count, failure is equivalent to certificates at every sufficiently large depth with some fixed finite weight bound.
* Failure anywhere in the pentagon problem is equivalent to one certificate at some level m and some strict grid point of denominator 4^m, with the bounds displayed above. It is also equivalent to such examples at every sufficiently large m for one fixed count.
* The positive lower grid density formulation holds as well. A certificate survives the [finite boundary tests](FiniteRim.md) at the same shape and count.

[`original_refutation`](BucketExact.lean) returns the exact convex-body, five-extreme-point and negated joint-law predicates. No such refutation is exhibited here.

## Reproduction

Run `bash verify.sh bucket.modules` in the [documented environment](README.md#reproduction) to replay the 117-module list. The incremental check rebuilt six files in an empty output directory with 111 published imports matched by source hash. The [audit](BucketExactAudit.lean) prints the signatures and transitive axioms. No priority or platform acceptance is claimed.
