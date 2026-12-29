# Three copies across the band and the half-cut out-of-band region

Liuning Peng (Magicalliuning), with AI assistance in mathematical exploration, proof construction, Lean formalization and checking. December 2026.

## Result

For `u, v ∈ (0, 1)`, let `K(u, v)` be the beveled unit square

    conv{(0,0), (1,0), (1,u), (v,1), (0,1)}.

Its normalized area law admits a three-copy coupling of constant vector sum whenever

    (u ≤ 1/2 ∨ u ≤ v (1 + u))  ∧  (v ≤ 1/2 ∨ v ≤ u (1 + v)).

This unites two independently proved regions:

1. **The closed band `|1/u − 1/v| ≤ 1`** (`u ≤ v(1+u)` and `v ≤ u(1+v)`), proved in [SkewThree.lean](SkewThree.lean).
2. **The unbounded out-of-band half-quadrant `0 < u ≤ 1/2`, `0 < v < u/(1+u)`** (and its coordinate-exchange partner `0 < v ≤ 1/2`, `0 < u < v/(1+v)`), proved in [SkewOutHi.lean](SkewOutHi.lean).

In particular, every two-parallel-side pentagon with `0 < u, v ≤ 1/2` admits a 3-copy coupling (`half_square_three`). Invertible affine images are included (`affine_three_wide`), together with the intrinsic determinant form `parallel_three_wide` for any counterclockwise pentagon `ABCDE` with `AB ∥ DE` and `AE ∥ BC`, returning the exact Left to Solve predicate. Combining with [SkewFour.lean](SkewFour.lean), all-count mixability (`∀ n ≥ 3`) on this entire region is equivalent to five copies (`remaining_counts_wide`).

The remaining 3-copy gap for two-parallel-side pentagons is confined to the two symmetric corner wedges `1/2 < u < 1, 0 < v < u/(1+u)` and `1/2 < v < 1, 0 < u < v/(1+v)`. Five copies for general unequal cuts and arbitrary four-parameter pentagons remain outside these files. No independent review or platform acceptance is claimed.

## Proof architecture

### In-band region (`SkewThree.lean`)

The lower open band `0 < u < 1`, `u < v(1+u)`, `v < u` is parametrized over `(0, ∞)²` and split into three cells ([TriBox1.lean](TriBox1.lean), [TriBox2.lean](TriBox2.lean), [TriBox3.lean](TriBox3.lean)) using barycentric tables whose polynomial weights and signed boundary cancellations are verified in the Lean kernel. Continuity and closedness of the feasible set (`Skip.closed_feasible 3`) close the band boundary `u = v(1+u)`, `BevelAll` covers `u = v`, and coordinate exchange `exchange3` covers `u < v`.

### Out-of-band half-quadrant via shared-triangle Birkhoff certificates (`SkewOutHi.lean`)

On `0 < u ≤ 1/2`, `0 < v < u/(1+u)`, write `u = 1/(1+s)` and `v = 1/(2+s+t)` with `s = 1 + x` (`x ≥ 0`) and `t = y > 0` ([SkewOutChart.lean](SkewOutChart.lean)). Three 3-point columns summing to `3g` stay strictly inside the scaled pentagon identically over `[0, ∞) × (0, ∞)`:

* `X₃ = (O, C, (fₓ, 1 + g_y − u))`,
* `Y₃ = (B, E, (fₓ, g_y))`,
* `Z₃ = (B, D, (fₓ − v, g_y))`.

[BirkhoffShared.lean](BirkhoffShared.lean) proves a general soundness theorem (`published_of_shared`) for shared-triangle Birkhoff–von Neumann polynomial certificates: for `m` blocks of `n × n` nonnegative bivariate integer polynomials `M r i j` with constant row and column sums `Tr r`, individual entries `M r i j` need not be divisible by `det(X r i, Y r i, Z r j)` — only the aggregated polynomial sum over all block slots mapping to each unordered triangle `t` must equal `D t * C t`, where `det(T t) = g_scale · sgn(t) · D t`, and `∑ sgn(t) C t ∂(T t) = n · W · ∂P` with `W > 0`.

[SkewOutHiData.lean](SkewOutHiData.lean) supplies a 5-block certificate over 24 oriented triangles with `decide +kernel` checks for nonnegativity, row/column sums, triangle aggregation, and all 23 interior/boundary edge balances. [SkewOutHi.lean](SkewOutHi.lean) connects the data to `published_of_shared`, and [SkewThreeWide.lean](SkewThreeWide.lean) combines `SkewThree` and `SkewOutHi`.

See [SkewThreeAudit.lean](SkewThreeAudit.lean), [SkewOutHiAudit.lean](SkewOutHiAudit.lean), and [SkewThreeWideAudit.lean](SkewThreeWideAudit.lean) for type and transitive axiom checks.
