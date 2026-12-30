# Complete mixability for convex pentagons

Liuning Peng (Magicalliuning), with OpenAI Codex assistance in mathematical exploration, proof construction, Lean formalization and checking. December 2026.

Let K be a compact convex subset of the Euclidean plane with nonempty interior and exactly five extreme points. List them in counterclockwise order as a, b, c, d, e. Write g for the integral of the identity with respect to normalized area on K.

**Two explicit parameter families for arbitrary pentagons.** [The diagonal sign cover](SignCover.md) replaces an implicit shape domain by two families of independent half-line parameters. For three copies each family has three fixed balanced columns. A separate four-positive-parameter chart uses an opposite supporting vertex.

**Every n ≥ 3 for all convex pentagons with two pairs of parallel sides.** [One polynomial certificate for the entire remaining three-copy corner](AllCorners.md) closes the two-parameter family and its invertible affine images. See [the joint-law theorem](CornerAll.lean) and [the exact predicate and remaining cases](CornerConclusion.lean).

[Finite side and segment tests](SideTests.md) reduce the search to the values of two scalar functions at each internal knot. The common linear motion criterion proves complete mixability on the original input. The test with ten free side weights applies when excluding a counterexample chosen by global minimization.

**An equivalent test for each individual pentagon.** [Varying the linear image of one fixed shape](MovingSides.md) permits a joint law whose pooled marginals are a mixture of area and explicit affine densities along sides. The area coefficient can even be zero. Each successful test yields the original all-uniform joint law.

**Two diagonals with strictly interior completions.** [A determinant test and three-column reduction](Diagonals.md) select four different vertices that can be paired into two centered triples in every pentagon. For n = 3, 4, 5 the resulting linear systems use at most 9, 12, 15 sites, respectively.

**The extremal list is a genuine pentagon.** [Excluding redundant vertices](StrictObstruction.md) makes all ten side equalities unconditional at a counterexample selected by minimization. For that same centered polygon, every finite choice of sites admits a feasible table of simplex averages.

[Stationarity at a negative minimum](Stationarity.md) removes the centroid drift by a linear correction. Any failure produces a positive-area limiting list with zero first variation along every admissible two-sided motion. For a strictly convex list this gives ten exact simplex-average equalities, two at each side.

**Five copies for every pentagon with two parallel pairs.** The [last strip and complete partition](PairedFive.md) remove all restrictions on the two cut parameters for five copies. Four copies already hold. All counts in this family are now equivalent to three copies on one explicit open corner.

[An attained minimum over centered shapes](Extremum.md) converts a counterexample into a single globally valid Lipschitz test with linear growth, minimized over all centered vertex lists and their limits. Every neighborhood of a negative minimizing list contains a genuine failing pentagon at the same short count. An exact formula describes the change of its signed integral under vertex motion.

[Two disjoint open regions](TwoRegions.md) now isolate all possible failures for two parallel pairs. The three-copy case is confined to one corner after ordering the parameters. Five copies are left on a narrow strip. All counts hold outside these two regions.

**Every n ≥ 8 for every convex pentagon.** [The two possible three-entry sums](AllEight.md) give a larger reflection overlap in the remaining rounding case. The theorem also covers any probability law with the same centroid and support in P that dominates (8/n) times normalized area. At n = 9 this allows a 1/9 component of arbitrary same-centroid mass.

[Five copies on 0 < u,v ≤ 6/25](LowerSquare.md) covers cuts arbitrarily close to the triangle limit, including unequal rates of approach. The proof uses two five-entry columns and 68 shared triangles.

[A nine-copy mixture with a 1/36 arbitrary component](Mixture.md) records an explicit application of the earlier measure bound. The second law may have atoms and must have the same mean and be supported on the pentagon.

[Quadratic-size verification of grid witnesses](Buckets.md) removes the enumeration of triples, quadruples and quintuples. Round each tile representative to the nearest lattice point, then use bounded integer tables on pair sums and sums of pairs. The criterion retains the one-level, eventual and positive-density equivalences, with no uniform cutoff on the search level.

[One pair inequality for all three short counts](TwoSites.md) gives an exact failure test with two continuous functions. Each inequality uses at most two free planar points. Separately, an auxiliary coupling with X+Y=Z+g raises any positive copy count by one. Two finite systems on triples now suffice for every count, with no separate search over four- or five-entry columns.

[Five copies on the closed square 1/5 ≤ u,v ≤ 1/4](SmallSquare.md) covers unequal cuts below the prior 7/27 threshold with a 21-block, 43-triangle certificate.

[Five copies for all cuts with 1/2 ≤ u,v < 1](UpperSquare.md) includes unequal cut parameters arbitrarily close to the square. A two-variable certificate uses 17 blocks and 49 triangles.

[Finite boundary columns](FiniteRim.md) removes the continuous site choices from the five-column sufficient criterion. A vertex has 10, 200 or 4000 candidate codes at three, four or five copies. The proof includes parallel-side degeneracies, ensures a valid choice always exists and retains the exact integer refutation criterion after screening.

**Five columns on the boundary of any convex pentagon.** [One column through each vertex](Inscribed.md) exists for every count n ≥ 3. The three short counts each have a sufficient linear test on at most 5n labels. The universal linear inequalities remain open.

**Nine copies and a quantitative margin.** [The first-moment argument](Nine.md) allows any probability law on P with the area centroid as mean and with at least 35/(4n) of normalized area, for n ≥ 9. This includes every convex pentagon with its uniform law.

**Every count from eight on with two parallel pairs.** [Three five-copy regions](Eight.md) cover the entire remaining three-copy corner. Thus on each such pentagon at least one of 3 or 5 holds. The overlap with the earlier three-copy region gives all n ≥ 3.

**A fixed twelve-point test for three copies.** [Five explicit boundary columns](Rim.md) reduce the outstanding two-parallel-pair corner to linear feasibility with no auxiliary point search. The test is sufficient. A feasible array alone gives no counterexample.

**All counts from ten on, for every convex pentagon.** [A finite test on the three barycentric weights](Ten.md) proves the ten-copy case. [A single rounding argument](PentEleven.lean) handles eleven and above. See the [Lean signature and axiom audit](PentTenAudit.lean).

**Every convex pentagon at eleven copies and above.** [Odd numbers of remaining entries](Eleven.md) use the three-copy integral test on a centrally symmetric intersection. The argument covers arbitrary pentagons, with [the full signature](PentElevenAudit.lean) in dimension two.

**All counts from twelve on, without shape restrictions.** [The two rounding cases](Twelve.md) cover every full-dimensional convex pentagon. At one common height, round three contact weights down for two reflected pairs or round them up for one. [The public signature](PentTwelveAudit.lean) uses the original uniform-area and complete-mixability definitions.

**Three copies across the band and the half-cut out-of-band region.** [SkewThreeWide.md](SkewThreeWide.md) unites two independently proved regions for beveled squares `K(u, v)` with `u, v ∈ (0, 1)`: the closed band `|1/u − 1/v| ≤ 1` ([SkewThree.lean](SkewThree.lean)) and the unbounded out-of-band half-quadrant `0 < u ≤ 1/2, 0 < v < u/(1+u)` together with its symmetric partner ([SkewOutHi.lean](SkewOutHi.lean), using the general shared-triangle Birkhoff–von Neumann polynomial engine [BirkhoffShared.lean](BirkhoffShared.lean)). [SkewThreeWide.lean](SkewThreeWide.lean) covers all two-parallel-side pentagons satisfying `(u ≤ 1/2 ∨ u ≤ v(1+u)) ∧ (v ≤ 1/2 ∨ v ≤ u(1+v))` (including the entire square `0 < u, v ≤ 1/2`), all invertible affine images, and reduces all counts `n ≥ 3` on this region to five copies alone (`remaining_counts_wide`).

**Four copies for arbitrary corner cuts of parallelograms.** [The two-parameter result](SkewFour.md) allows independent fractions p,q in (0,1) on the two adjacent sides. In a counterclockwise pentagon it suffices that AB ∥ DE and AE ∥ BC. [SkewFour.lean](SkewFour.lean) reduces the remaining counts for this class to 3 and 5.

**All equal cuts of parallelograms.** [The complete parameter range](AllBevels.md) is now verified. For every 0 < p < 1, the portion of the unit square with x+y ≤ 1+p and all its invertible affine images have the required law at every n ≥ 3. [BevelCuts.lean](BevelCuts.lean) gives an intrinsic test in terms of three parallelisms and excludes these shapes from the residual question.

**Initial interval of clipped squares.** For 9/20 ≤ p ≤ 3/5 the uniform law on the part of the unit square satisfying x+y ≤ 1+p is n-completely mixable for every n ≥ 3, including all invertible affine images. [The proof](Bevel.md) uses 23 representative tables with polynomial weights. [BevelAudit.lean](BevelAudit.lean) checks the exact problem interface.

**A four-copy positive example and a sharp distinction.** [The trimmed triangle](Trim.md) is four-completely mixable by thirteen tables. One contact set nevertheless prevents every admissible measurable weighting of the two-free-coordinate reflections from reaching the required threshold. [TrimAudit.lean](TrimAudit.lean) includes the joint limitation for counts three and four.

**Upper bounds on a contact triangle.** [Three disjoint corner pairings](Corners.md) give polynomial restrictions on the weights and area. A four-copy failure requires a contact triangle of area below 11/12 of the pentagon, and a five-copy failure requires one below 60/73. [AreaResidual.lean](AreaResidual.lean) proves the combined reduction.

**A limitation at three copies.** [All contact-pair weights can fall short](Limit.md) on a pentagon whose normalized area is provably n-completely mixable for every n ≥ 3. This rules out the weighted criterion as a universal sufficient strategy by itself.

**One weighted test for three, four and five copies.** [Measurable pair weights](Weights.md) account for the load at both endpoints. The earlier two-reflection test follows. [A five-copy comparison](SameAreas.lean) proves that individual overlap areas alone cannot decide whether two successive deletions cover enough of the pentagon.

**A uniform inner region for the contact triangle.** In any five-copy failure, the triangle must contain g−(P−g)/100 in its interior and all three weights must exceed 1/101. [ContactBounds.md](ContactBounds.md) includes the upper restrictions and the proof. [ContactBounds.lean](ContactBounds.lean) integrates them with the earlier reductions.

**Exactly three contacts in a five-copy failure.** [The interval matching argument](ThreeContacts.md) eliminates both a contact segment through the centroid and a zero weight in the three-point representation. [ThreeContacts.lean](ThreeContacts.lean) restricts the five-copy branch to three affinely independent contacts with all weights positive. This case remains open.

**Parallel chords near the centroid.** [The normalized section bounds](Chord.md) apply to every direction and every height up to 3/8 after normalizing both area and central width to 1. They include an independent Lean derivation of the classical planar Grünbaum constant.

**Reflection centers in a quarter-scale pentagon.** [The overlap estimate](Offset.md) proves that reflection about any point in g+(K−g)/4 retains at least half the area. A ray estimate gives explicit convex regions which every prefix from one common contact set must avoid in a four- or five-copy failure. See [OffsetTest.lean](OffsetTest.lean).

**Two successive reflections.** [The area test](Reflections.md) restricts five-copy failures to configurations where nine ordered comparisons are all strict. It can be used together with the earlier geometric and density reductions. [PThree.lean](PThree.lean) includes the residual equivalence. Whether the nine scores always include one reaching the required threshold remains open.

**Single-level reduction with bounded integers.** [DyadicWitness.lean](DyadicWitness.lean) reduces failure to the existence of a certificate at some integer level m with denominator 4ᵐ and all 3·4ᵐ integer weights between −m and m. An actual failure would produce a certificate at every sufficiently large level for one fixed count. See [the bounded test](Height.md). The unrestricted assertion remains open.

**A single resolution and an integer certificate.** [MeshInteger.lean](MeshInteger.lean) shows that an actual failure is equivalent to one integer vector satisfying an explicit finite linear system for one strict grid shape. Each shape of denominator N uses at most 3N entries. The positive direction is an asymptotic count of rejected shapes. See [the test and proof](Mesh.md). The count bound remains unproved.

**Density reduction for all pentagons.** [A common test on fine grids](Grid.md) gives an equivalence. Any genuine failure yields one of the counts 3, 4, 5 and one continuous separating test working on a positive fraction of every sufficiently fine four-parameter grid. Thus sound sufficient criteria may leave a sparse set uncovered. The required bound on that exceptional set remains open. See [GridReduction.lean](GridReduction.lean).

**Explicit all-count region.** [A closed coordinate test](Explicit.md) allows each of ten vertex coordinates to move by at most 10⁻¹⁰. With a centroid check the bound becomes 10⁻⁸. Any invertible affine image is allowed. In normalized coordinates only four vertex parameters remain. See [ExplicitFamily.lean](ExplicitFamily.lean).

**Fixed-size sufficient condition.** [Four selected columns](Finite.md) gives a finite linear infeasibility test with at most 25 labels for each count from 3 to 5. [FiniteResidual.lean](FiniteResidual.lean) proves the reduction. Universal existence of suitable columns remains unproved.

**All counts on an open family.** [OpenFamily.lean](OpenFamily.lean) proves the existence of a single positive radius around the ordered five vertices (0,2), (−4,1), (0,0), (3,0), (2,1). Under independent Euclidean displacements of every vertex smaller than that radius, the convex hull is still a full-dimensional pentagon and its normalized area law is n-completely mixable for every n ≥ 3. See [the proof and its limits](Neighborhood.md). The earlier argument gives an existential radius. The explicit version above supplies guaranteed lower bounds.

**Reference pentagon.** Let K be the convex hull of (0,2), (−4,1), (0,0), (3,0), (2,1). For every integer n ≥ 3 the uniform area law on this K admits a constant-sum coupling. The sum is n times (−1/5,13/15). The theorem [Sample.every](ThreeExample.lean) uses the original Left to Solve predicate. This is a specific pentagon with unequal centroids. The arbitrary-pentagon problem remains open in this project.

**Three copies for this K.** Let A,B,C,D,X be the vertices listed above. Add U=(−3/5,3/5), V=(2/5,8/5), W=(7/5,3/5). The triples ACU, BDV and BXW all sum to three times the area centroid. [ThreeExample.lean](ThreeExample.lean) uses 13 tables with columns permuting those triples. Each row is a nondegenerate triangle. After weighting the tables, the directed edges cancel to the boundary of K, using the subdivision of AW at V. Linear programming suggested the support. The Lean proof verifies all membership, determinant, subdivision and rational weight calculations internally. There is no solver dependency.

**Four copies.** [Opposite pairs of triangles](Four.md) gives a geometric sufficient condition. [FourExample.lean](FourExample.lean) applies it to the same unequal-centroid pentagon as the five-copy test below. This supplies the four-copy step of the all-count result.

**Matching centroids, five copies.** If a + b + c + d + e = 5g, then there is a probability law on five points of K with each marginal equal to normalized area on K and with sum 5g almost surely. No rotational symmetry is assumed.

**Unequal centroids, five copies.** A separate sufficient condition uses a linear system with ten residual weights. It applies, for example, to the pentagon with vertices (0,2), (−4,1), (0,0), (3,0), (2,1). See [the construction and example](Transfer.md), [the interface](Further.lean) and [the exact witness](Unequal.lean).

The Lean entry points for matching centroids are [FiveReduction.lean](FiveReduction.lean) (`PentMix.five_of_vertex_average`, `PentMix.remaining`) and [VertexMean.lean](VertexMean.lean) (`Centered.five`). The latter specifies the sum. The first uses the exact joint-law predicate of the [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/0d6b8b3a04986ddcd470e84d5a2814847bc513d3/statements/finance-convex-body-complete-mixability.lean) by @nlhoahiep. [Statement.lean](Statement.lean) keeps the three definitions and proves the equivalence with this formulation. The original open theorem is omitted.

For each fixed pentagon, all counts from three onwards are equivalent to counts 3, 4 and 5 together, by concatenating joint laws. Any failure implies a failure at one of those counts on the same body. The five-copy result above removes the matching-centroid case from the last count. Three and four copies for general pentagons and five copies outside both criteria remain outside this proof.

## Proof for matching centroids

Use the continuous dual test for complete mixability. Suppose the sum of f on every admissible five-tuple is nonnegative. For a triangle of vertices, integrate f in standard simplex coordinates and symmetrize over all six orders. Call this value R. Multiplication by the positive doubled area gives the integral over the physical triangle.

1. Take three columns that are permutations of the vertices. Interpolating with common simplex coordinates preserves the required sum. [Rates.lean](Rates.lean) uses 22 such tables. [Potentials.lean](Potentials.lean) eliminates variables by explicit linear inequalities to obtain five real numbers of sum zero, one per vertex. On every triangle of distinct vertices, R is at least the sum of the three corresponding numbers.
2. Score a fan triangulation by multiplying these lower bounds by the respective doubled areas and adding. Choose a fan whose score is maximal. Its middle triangle determines the affine interpolation of the three corresponding vertex numbers. Comparing with the two adjacent diagonal flips shows that the two remaining numbers lie below or on this plane.
3. Each of those two remaining vertices occurs in just its ear triangle. The centroid identity implies that each ear accounts for less than three fifths of the area. Substituting the plane and the two deficits therefore gives a nonnegative fan score. See [FanBound.lean](FanBound.lean). This proves the integral test, and the compact representation theorem gives the joint law.

## Reproduction

Use Lean 4.33.1 and [Mathlib at 0df444a3](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). With a built checkout of that revision, set `PENT` to the absolute path of this directory. From the Mathlib checkout run

```sh
lake env bash "$PENT/verify.sh"
```

The script builds the modules in [dependency order](modules) in a fresh directory. Only Mathlib and its dependencies are required. [Audit.lean](Audit.lean), [ExtraAudit.lean](ExtraAudit.lean), [FourAudit.lean](FourAudit.lean), [ThreeAudit.lean](ThreeAudit.lean), [LocalAudit.lean](LocalAudit.lean), [FiniteAudit.lean](FiniteAudit.lean), [ExplicitAudit.lean](ExplicitAudit.lean), [GridAudit.lean](GridAudit.lean), [MeshAudit.lean](MeshAudit.lean), [HeightAudit.lean](HeightAudit.lean) [PAudit.lean](PAudit.lean) [OffsetAudit.lean](OffsetAudit.lean) [ChordAudit.lean](ChordAudit.lean) [ContactAudit.lean](ContactAudit.lean) [RatioAudit.lean](RatioAudit.lean) [WeightsAudit.lean](WeightsAudit.lean) [LimitAudit.lean](LimitAudit.lean) [AreaAudit.lean](AreaAudit.lean) [TrimAudit.lean](TrimAudit.lean) [BevelAudit.lean](BevelAudit.lean) [AllBevelAudit.lean](AllBevelAudit.lean) and [SkewAudit.lean](SkewAudit.lean), [SkewThreeAudit.lean](SkewThreeAudit.lean), [SkewOutHiAudit.lean](SkewOutHiAudit.lean), and [SkewThreeWideAudit.lean](SkewThreeWideAudit.lean) print types and transitive axioms. The [author-side replay](checks.txt) used a single empty output directory and prebuilt Mathlib dependencies. No independent review or platform acceptance is claimed. The hashes in SHA256SUMS can be checked from this directory with `shasum -a 256 -c SHA256SUMS`.

## Sources

- R. Wang, [Open Problem 5, §2.5](https://arxiv.org/pdf/1411.6190#page=16).
- C. Grunspan, [convex quadrilaterals, v2](https://zenodo.org/records/25563853), for duality and common barycentric tables. J. Kulhia, [v2, Remark 81](https://zenodo.org/records/25421222), for addition of copy counts.
- The modules in `lib/` adapt earlier work in this project, including the compact duality argument for symmetric bodies and the [regular polygon formalization](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/tree/c78a11b3a7e0f7b791958259a5fac28674249b93/formalization). All Lean dependencies specific to this result are included here.
- See [NOTICE](NOTICE) for attribution of the upstream definitions and their Apache-2.0 license.
