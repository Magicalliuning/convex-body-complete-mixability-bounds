# A closed, computable neighborhood for every copy count

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. See [the project notes](README.md) for sources, toolchain and reproduction. The proof uses the [earlier local construction](Neighborhood.md) and supplies explicit bounds.

Let the five reference vertices in order be

    A = (0,2), B = (−4,1), C = (0,0), D = (3,0), E = (2,1).

The area centroid is g₀ = (−1/5,13/15). All distances in the two tests below are **coordinatewise absolute errors**. Either test suffices.

- Each of the ten vertex coordinates differs from its reference value by at most 10⁻¹⁰.
- Each vertex coordinate differs by at most 10⁻⁸, and each coordinate of the actual area centroid differs from g₀ by at most 10⁻⁸.

**Conclusion.** The convex hull is a full-dimensional pentagon. Its normalized area law is n-completely mixable for every integer n ≥ 3. The bounds include their endpoints. No optimality of either constant is asserted.

## Affine test

For a proposed ordered list of vertices a,b,c,d,e, write [XYZ] = det(Y−X,Z−X). If [cda] is nonzero, compute

    F(x) = (3[cxa]/[cda], 2[cdx]/[cda]).

This sends a,c,d to A,C,D. Apply the tests to A,F(b),C,D,F(e). In particular, the first test now uses just four real numbers. The second uses the area centroid in these same normalized coordinates. [ExplicitFamily.lean](ExplicitFamily.lean) defines the centroid via the three fan triangles in `meanData` from [FiniteCuts.lean](FiniteCuts.lean). The theorem `chart_every` transfers the resulting joint law to the proposed hull. Either sign of [cda] is allowed. More generally, `Check.image` applies to any invertible affine image of any passing pentagon.

## Proof bounds

1. In [VertexControl.lean](VertexControl.lean), coordinate errors at most ρ = 10⁻¹⁰ imply errors at most 72ρ for each signed doubled triangle area, at most 216ρ for the doubled area of the polygon and at most 14ρ in the two area ratios defining the fan centroid. Each of the two moving points on diagonals changes by at most 113ρ in either coordinate. The centroid changes by at most 76ρ. This implies the second test.
2. The centroid determines the additional nodes in the three systems. The bounds of the second test give node errors at most 10⁻⁷. Strict convex order, locations of the extra nodes in vertex triangles and independence of the two affine corrections are verified in [PivotControl.lean](PivotControl.lean) and [Estimate3](Estimate3.lean), [Estimate4](Estimate4.lean), [Estimate5](Estimate5.lean).
3. At the reference configuration each row determinant has absolute value at least 1/3. The determinant changes by at most 72·10⁻⁷, and its reciprocal changes by at most 10⁻⁴. Let m be the maximum absolute free edge value in the normalized dual test. The row numerator has magnitude at most 3m. The resulting change in a table inequality is at most 3nm/10000. See [ExplicitCore.lean](ExplicitCore.lean).
4. For each count, the reference linear system, even relaxed by those errors, together with nonpositive boundary forces every absolute edge value to be strictly smaller than m if m is positive. This is impossible by the definition of m. [Bound3](Bound3.lean), [Bound4](Bound4.lean) and [Bound5](Bound5.lean) prove the scalar inequalities in Lean. The boundary cannot be negative, so the edge criterion gives a probability coupling with the required marginals.
5. The three counts are combined by addition. Volume transport in [Coordinates.lean](lib/Coordinates.lean) uses the absolute determinant. The normalization cancels this factor.

The all-count result `explicit_box` uses the original Left to Solve joint-law predicate. The equivalence `outside` excludes the certified affine images from further consideration and retains the unproved cases. No conclusion follows merely from failure of these tests.
