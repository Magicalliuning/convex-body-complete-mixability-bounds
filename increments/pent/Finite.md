# A sufficient condition with four selected columns and at most 25 labels

This is a fixed-size reduction for convex pentagons. The remaining assertion is that the required choices of columns can be made. The proof does not establish that assertion, and a failure of the condition alone gives no counterexample to Wang's problem.

Liuning Peng (Magicalliuning) with OpenAI Codex assistance. The [proof of the edge criterion](lib/PentagonCriterion.lean) uses common barycentric interpolation in the spirit of [Grunspan v2](https://zenodo.org/records/25563853).

## Geometric input

Let p₀,…,p₄ be the five vertices in counterclockwise order and g the area centroid. In [FiniteCuts.lean](FiniteCuts.lean), `meanData` uses only vertex coordinates and signed doubled areas. It equals g by the area and first moment identities. To certify membership of a chosen point use the three determinant inequalities of one of the fan triangles 012, 023, 034.

Fix n in {3,4,5}. Choose four columns of n such points, each summing to ng. Repetitions are allowed. Label the five vertices and every entry of the four columns separately, even if some positions coincide. There are 5+4n labels. Write Vᵢ for a label's position and D(i,j,k) for det(Vⱼ−Vᵢ,Vₖ−Vᵢ). For the pinning step choose two indices j,k among the last three vertices such that g and the centroids of triangles 01j and 01k are noncollinear. Such a pair exists because the three triangle centroids form a translated, scaled copy of the nondegenerate triangle 234. The implementation also permits any other choice passing the determinant checks.

## Finite linear test

With these positions fixed, look for real numbers A(i,j) satisfying all the following requirements.

1. A is antisymmetric. Every entry from vertex 0 is zero. Entries (1,j) and (1,k) for the chosen pair are zero.
2. A(1,2)+A(2,3)+A(3,4) equals −1.
3. On any collinear triple i,h,l, the sum A(i,h)+A(h,l)+A(l,i) is zero.
4. For every three words of length n over the labels, each with vector sum ng, consider the table having them as columns. If every row (i,h,l) has D(i,h,l) nonzero, require the sum over rows of

       (A(i,h)+A(h,l)+A(l,i)) / D(i,h,l)

   to be nonnegative.

This is `Rejection`. The fourth requirement includes words made by recombining labels. Working with a subset of its inequalities is enough to prove infeasibility. In the largest case the skew array has at most 300 independent entries before the zero constraints. Checking every possible word by enumeration could still be expensive.

## Implications

**Infeasibility for one choice** proves n-complete mixability. In [FiniteResidual.lean](FiniteResidual.lean), `Pass` asserts that such a choice exists. `Pass.mix` and `Pass.every` give the fixed-count and all-count conclusions respectively. `via_four_words` leaves one explicit geometric hypothesis over real vertices with no unbounded precision parameter. Each count may use different points.

**An actual failure of mixability** implies feasibility for every selection of four columns with the same independent pinning pair. Indeed, failure supplies a negative boundary test. [Force.lean](Force.lean) clears edges by circulation and an affine correction vanishing at the centroid, then scales the negative boundary to −1. The correction preserves all table sums. Restricting to the labels gives the finite array, including the collinear equalities. This reasoning applies before selecting any columns. The proof of `failure_at_same_body` also confines any failure to 3, 4 or 5 on the very same pentagon and rules out previously certified branches.

**No converse to this failure implication is assumed.** The unknown array may depend on the chosen points. Even feasibility for every choice has not been shown to give a global separating test or a failure of mixability.
