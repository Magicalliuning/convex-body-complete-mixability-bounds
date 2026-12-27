# Complete Mixability of Uniform Laws on Convex Bodies: Partial Theorems and Lean 4 Reduction

**Author:** Liuning Peng (ORCID: [0009-0004-2819-1782](https://orcid.org/0009-0004-2819-1782))

## Honest Completion Status

The full general conjecture (`finance-convex-body-complete-mixability`: uniform law on every compact convex body $K \subset \mathbb{R}^d$ is $n$-completely mixable for all $n \ge d + 1$) remains **OPEN**. No counterexample was found.

This repository timestamps the verified Wave-1 progress (109/109 internal audit checks passed, 15 self-contained Lean 4.33.1 files using only the standard three axioms `propext`, `Classical.choice`, `Quot.sound`):

- **Lean 4.33.1 reduction (`lean/IntegerWitness.lean` and supporting modules):** Formalizes the exact equivalence between the existence of a counterexample to the general conjecture and the existence of a finite integer separation certificate for a rational convex hull at the critical number of copies $n = d + 1$.
- **Analytic theorems (`docs/`):**
  - Arbitrary non-degenerate simplices and Hausdorff open neighborhoods for all critical $n \ge d + 1$ (including non-symmetric bodies);
  - Ellipsoids and explicit stability neighborhoods (`DISK_1001`, `SYMMETRIC_PLANE_NEIGHBORHOOD`, etc.);
  - Convex direct sums, double cones, asymmetric bipyramids, half-disk affine families, and concave power densities $h^k$.
- **Exact rational/integer certificates (`scripts/`, `data/`):** Grid relaxations, high-dimensional probes, and continuous coupling certificates.

*(A Wave-2 continuation covering quadratic-lens asymmetric neighborhoods and quantitative four-dimensional margins is in progress and will be added in a subsequent release.)*

## Prior-Art Attribution

- R. Wang, *Complete mixability*, `arXiv:1411.6190v3` (Open Problem 5);
- T. Boulden, `doi:10.5281/zenodo.25027076` and `doi:10.5281/zenodo.25053084`;
- R. Shmalo, `doi:10.5281/zenodo.25308811` (linear-in-$d$ copy bounds);
- C. Grunspan, `doi:10.5281/zenodo.25563853` (v2.0, planar convex quadrilaterals only).

## Verification

```bash
shasum -a 256 -c SHA256SUMS.txt
```

## License

MIT License (see `LICENSE`). Third-party references are cited, not redistributed.

*AI assistance disclosure:* Mathematical drafts, Lean 4 formalizations, and verification scripts were developed with substantial AI assistance; independent human peer review is not claimed.
