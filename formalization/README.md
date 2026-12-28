# Complete mixability of convex bodies — Lean 4 proofs

The eight manifest entries below cover 18 checked theorem statements, including special cases and corollaries. The first two entries share the same 15 base modules. Source names are local to each group. See [the manifest](manifest.json) for the exact declarations and SHA-256 hashes and [VERIFY.md](VERIFY.md) for a clean replay.

## Regular polygons

* [pentagon-three](src/regular-polygons/Pentagon3.lean) constructs a joint law of three uniform points in the centered regular pentagon, at every orientation, whose sum is zero almost surely.
* [regular-polygons](src/regular-polygons/RegularAll.lean) proves the result for every regular planar polygon with at least three sides and every integer number of copies at least three, including arbitrary center, orientation and positive scale. The sum is the number of copies times the center. [Direct.lean](src/regular-polygons/Direct.lean) treats the four-copy pentagon and the four-, five- and eight-copy heptagon. Eight follows by joining two blocks of four.

The written constructions are in [the first note](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/pull/1) and [the follow-up](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/pull/2). The formal development proves their existence conclusions. It does not check each of the numerical tables or sampling procedures in those notes. J. Kulhia's [formalization of Corollary 96](https://github.com/jaakkokulhia/mixes-lean/blob/c73d21a893530a7244fbc9627ce8f63fa938827e/Mixes/PolyFinal.lean#L26-L54) explicitly separates five numerical cases.

## Perturbations and geometric consequences

Write U(C) for normalized volume. A mixture parameter p denotes added mass relative to the original mass, so the mixture is (U(C) + pσ)/(1+p). The perturbing probability σ is centered and may have atoms. Each joint law has the prescribed marginals and constant sum almost surely.

* [parallelogram](src/parallelogram/CoreTheorem.lean) covers a planar convex body containing a parallelogram with the same centroid and at least 48/49 of its area. [The square mixture](src/parallelogram/Mixture.lean) allows p ≤ 1/56 and perturbations supported in the 1.1 dilation. Both apply to every n ≥ 3.
* [four-dimensional](src/four-dimensional/Mixture.lean) allows p ≤ 1/375000 in the 1.1 dilation of an origin-symmetric four-dimensional core, for every n ≥ 5. [The volume corollary](src/four-dimensional/VolumeCorollary.lean) treats a centered convex body between the core and its dilation with volume ratio at most 375001/375000.
* [odd-critical](src/odd-critical/Mixture.lean) treats odd d ≥ 3 and exactly n = d+1. With L = 2d(20/3)^d + d² 12^d, it allows p ≤ 1/L in the 1.1 dilation and gives [the corresponding volume bound](src/odd-critical/VolumeCorollary.lean).
* [planar-reserve](src/planar-reserve/PlanarMixture.lean) treats every origin-symmetric planar core, n ≥ 3, and perturbations supported in aC for 1 ≤ a < 2 with p ≤ 25(1−a/2)²/3026. Further statements cover [measure domination](src/planar-reserve/DominatedLaw.lean), [a measurable outer layer](src/planar-reserve/MeasurableSandwich.lean), and [a reflection-overlap area bound](src/planar-reserve/ReflectionArea.lean). The last condition is |K ∩ (−K)| ≥ (556/557)|K| for a centered planar convex body.

## Other prescribed marginals and constraints

* [gauge-perimeter](src/gauge-perimeter/GaugePerimeter.lean) starts from the gauge p of a planar convex body D with the origin in its interior. The three marginals are uniform on the symmetrized set C = {x : p(x)+p(−x) ≤ 2}. The vectors sum to zero and their three original gauge values sum to two simultaneously, almost surely. The marginal is on C.
* [simplex-cone](src/simplex-cone/SimplexConeMain.lean) treats a centered full-dimensional simplex of dimension d ≥ 2 and n ≥ d+1. One designated coordinate has the radial pushforward of normalized volume to the boundary, and every other coordinate has the normalized volume law. Their sum vanishes almost surely. Cone probability is distinct from a general surface-area prescription.

## Attribution and limits

These are formal proofs of the stated results. The general nonsymmetric convex-body question remains outside their scope. No priority, optimality of constants or platform acceptance is claimed. The developments draw on earlier notes in this project, [the symmetric-body proofs](https://github.com/Magicalliuning/symmetric-convex-body-three-copies), and the literature acknowledged in [the repository overview](../README.md). Relevant background includes [Wang's question 5](https://doi.org/10.1214/14-PS250), Boulden's [planar](https://doi.org/10.5281/zenodo.25027076) and [higher-dimensional](https://doi.org/10.5281/zenodo.25053084) manuscripts, and [Kulhia's construction](https://doi.org/10.5281/zenodo.25421222).

OpenAI Codex assisted with proof development, writing, formalization and testing. Each frozen package was independently replayed and checked against its stated scope in a separate Codex session. This is internal verification, without a claim of human peer review.

