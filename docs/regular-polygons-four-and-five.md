# Zero-sum couplings for four points in a regular pentagon and four or five in a regular heptagon

**Theorem.** Let $P_k$ be a regular $k$-gon of inradius one centered at the origin. For each
$$
(k,n)\in\{(5,4),(7,4),(7,5)\}
$$
there exist random vectors $X_1,\ldots,X_n$ on a common probability space such that, for every $i$ and every planar Borel set $S$,
$$
\Pr(X_i\in S)=\frac{|S\cap P_k|}{|P_k|},
\qquad \Pr\!\left(\sum_{i=1}^n X_i=0\right)=1.
$$
Here $|\cdot|$ denotes area. The probability space can depend on the pair, and the points may be dependent.

Together with the [earlier construction for three points in a regular pentagon](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/blob/c22a85bda6fcce8500b37d953d87fca6bf6414d4/docs/regular-pentagon.md), these three constructions cover the four numerical cases of Kulhia's [Corollary 96(c)](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=68). The unconditional parts of that corollary and closure under addition then imply that **normalized area on every regular polygon is $n$-completely mixable for every integer $n\ge3$**. Section 5 details the dependencies.

We generate the positions of $n$ parallel chords with a single random vector of barycentric coordinates. The columns of a matrix determine the marginal density of a chord position. Its rows fix the sum of positions and give a lower bound on total chord length. Concavity extends this bound from the three rows to the whole simplex, so the conditional uniform laws on the chords can be coupled for every realization.

## 1. Coordinates for slicing

Write $\theta=\pi/k$ and $t=2\cos\theta$. Rotate one vertex onto the positive horizontal axis, then transform each point $(u,v)$ by
$$
(x,y)=(tu,\ v\cot\theta).
$$
The transformed vertices are $(2\cos(2j\theta),\sin(2j\theta)/\sin\theta)$. Area changes from $k\tan\theta$ to $kt$. Use the letters
$$
A=-t,\quad B=-1,\quad D=t^2-2,\quad E=2.
$$
For the heptagon also put
$$
C=1+t-t^2,\qquad F=D-1,\qquad G=1.
$$
We have $A<B<D<E$ for the pentagon and $A<B<C<F<G<D<E$ for the heptagon. We will use the relations
$$
\begin{array}{ll}
k=5: & 1<t<2,\quad t^2-t-1=0,\\
k=7: & \sqrt3<t<2,\quad P(t):=t^3-t^2-2t+1=0 .
\end{array} \tag{1}
$$
Indeed, the horizontal coordinates of all $k$ vertices sum to zero, giving $A+D=-1$ and $A+2\cos(4\theta)+D=-1$ in the two cases. In the heptagon $2\cos(4\theta)=-2\cos(3\theta)=3t-t^3=C$, giving (1).

The transformed region is $A\le x\le E,\ |y|\le h(x)$. Its concave half-height $h$ interpolates the points below linearly. Write $H$ for its maximum.

| $k$ | Vertices on the upper graph | $H$ |
|---|---|---|
| $5$ | $(A,1),(D,t),(E,0)$ | $t$ |
| $7$ | $(A,1),(C,t^2-1),(D,t),(E,0)$ | $t^2-1$ |

In particular the height at $C$ is $\sin(3\theta)/\sin\theta$. The target horizontal density is
$$
f(x)=\frac{2h(x)}{kt}\quad(A\le x\le E), \tag{2}
$$
and zero elsewhere. Its mean is zero since the linear map keeps the centroid at the origin. Given $x$, the vertical coordinate should be uniform on $[-h(x),h(x)]$.

## 2. Nine matrices

Each line gives one $3\times n$ matrix $M$. The three strings are its rows, with each letter standing for the real number defined above. The last entry is a weight $w$. **Select the matrix with probability $w/k$.** Number the matrices in order within each pair $(k,n)$.

| $(k,n)$ | Row 1 | Row 2 | Row 3 | $w$ |
|---|---|---|---|---:|
| $(5,4)$ | `ABDE` | `ADEB` | `BEAD` | $8-4t$ |
| $(5,4)$ | `ABDE` | `BDEA` | `DEAB` | $4t-3$ |
| $(7,4)$ | `ACFE` | `AGCD` | `CDAG` | $16-4t^2$ |
| $(7,4)$ | `ACFE` | `CGDA` | `GACD` | $2t-3$ |
| $(7,4)$ | `ACFE` | `GACD` | `DGAC` | $2t^2-t-3$ |
| $(7,4)$ | `ACFE` | `GADC` | `DGCA` | $2t^2-t-3$ |
| $(7,5)$ | `ABCDE` | `ACDEB` | `CDEBA` | $20-5t^2$ |
| $(7,5)$ | `ABCDE` | `BCDEA` | `EDABC` | $7t^2-21$ |
| $(7,5)$ | `ABCDE` | `BDAEC` | `CEDBA` | $8-2t^2$ |

For each pair the weights sum to $k$. They are positive by (1), using $2t^2-t-3=(2t-3)(t+1)$. For the given $(k,n)$ choose one $M$ from its group. Independently draw $\lambda$ from normalized area on $\{\lambda_r\ge0,\ \sum_{r=1}^3\lambda_r=1\}$. Apply an independent uniform permutation to the $n$ coordinates of $\lambda^\top M$ to obtain $U_1,\ldots,U_n$.

The abscissae of the upper vertices sum to $1$. Appending $B=-1$ gives $ABDE$ for the pentagon or $ABCDE$ for the heptagon. For four heptagon points combine $B$ with $D$ to form $F$, or combine $B$ with $E$ to form $G$. Each row is a permutation of one of the resulting strings, so pointwise
$$
\sum_i U_i=0. \tag{3}
$$

The sum of half-heights in each row exceeds $2H$. In the pentagon $h(B)\ge1$, giving a sum at least $2+t>2t$. In the heptagon $h(F),h(G)\ge t$, so every row, including the five-entry rows, gives at least $1+H+t$. Here $1+t-H=(2-t)(t+1)>0$. By concavity,
$$
\sum_i h(U_i)\ \ge\ \sum_{r=1}^3\lambda_r\sum_j h(M_{rj})
\ >\ 2H\ \ge\ 2\max_i h(U_i). \tag{4}
$$
This holds on the entire closed simplex.

**Why restrict the rows?** In the heptagon with five points, the zero sum alone does not force the chord inequality. Take $(E,E,A,A,z)$ with $z=2t-4$. The sum is zero and the first four half-heights sum to just $2$. Since $P(9/5)<0$ and $P$ increases on $[\sqrt3,2]$, we have $t>9/5$, so $z-C=t^2+t-5>0$ and $z<D$. Interpolation and (1) give
$$
h(z)-2=\frac{2(2-t)}{D-C}>0 .
$$
This illustrates why the joint support matters.

## 3. Horizontal marginals

### The density from one column

Sort the three entries of a column as $a<b<d$. Its scalar product with $\lambda$ has density
$$
T_{abd}(x)=
\begin{cases}
\dfrac{2(x-a)}{(b-a)(d-a)},&a\le x\le b,\\[4pt]
\dfrac{2(d-x)}{(d-a)(d-b)},&b\le x\le d,\\[4pt]
0,&\text{otherwise}.
\end{cases} \tag{5}
$$
On the first interval, the triangle where the scalar product is at most $x$ has relative area $(x-a)^2/((b-a)(d-a))$. On the second, take the complementary triangle from the other end. The only repeated-knot pattern in the table is $A,A,d$. Its density is $T_{AAd}(x)=2(d-x)/(d-A)^2$ on $[A,d]$ and zero elsewhere. No column is constant, so there are no atoms.

The independent permutation makes each $U_i$ have density
$$
g(x)=\frac{1}{kn}\sum_M w_M\sum_{j=1}^n T_{M_{\cdot j}}(x), \tag{6}
$$
where entries of the column in the subscript are sorted by value. With one-sided endpoint values, $g$ is continuous and piecewise affine on $[A,E]$, with $g(E)=f(E)=0$. In each group only the first matrix has a column with two copies of $A$, and it has exactly one, $A,A,L$. Here $L=B$ in the pentagon and $L=C$ in the heptagon. By (1), $L-A=t(2-t)$ and $L-A=t(4-t^2)$ respectively. Thus $w_1=n(L-A)/t$, and
$$
g(A)=\frac{2w_1}{kn(L-A)}=\frac2{kt}=f(A). \tag{7}
$$

### Auxiliary knots in the heptagon

We remove the breaks at $F,G$ for four points and at $B$ for five points. For such a knot $K$ let $I_K$ index the columns containing $K$, and let $a_j,b_j$ be the other entries of column $j$. Put
$$
J_M(K)=\sum_{j\in I_K}\frac{1}{(K-a_j)(K-b_j)}.
$$
Each column in this sum contains $K$ once. By (5) the right slope of $g$ at $K$ minus its left slope is $2\sum_M w_M J_M(K)/(kn)$, whether $K$ is the least, middle or greatest entry of the column.

**Four points.** Triples in the next table denote unordered columns. Write $J_i$ for the function of matrix $i$ in this group.

| $i$ | Columns with $F$ | $(F-A)(F-C)J_i(F)$ | Columns with $G$ | $J_i(G)$ |
|---|---|---:|---|---:|
| $1$ | $ACF$ | $1$ | $CDG,DEG$ | $D$ |
| $2$ | $CDF$ | $-(F-A)$ | $ACG,ACG$ | $2F$ |
| $3$ | $ACF$ | $1$ | $ACG,ADG$ | $t-3$ |
| $4$ | $CDF$ | $-(F-A)$ | $ACG,ADG$ | $t-3$ |

For $F$ use $D-F=1$. For $G$ use $(G-A)(G-C)=1/F=t^2+t-1$, $G-D=-F$ and $G-E=-1$. For instance, the first row gives
$$
J_1(G)=\frac{1/(G-C)-1}{G-D}=\frac1F-(1+t)=D.
$$
Substituting the weights makes both jumps vanish,
$$
\begin{aligned}
(F-A)(F-C)\sum_i w_iJ_i(F)
  &=7-(D-A)(2t^2+t-6)=0,\\
\sum_i w_iJ_i(G)
  &=4(4-t^2)D+2(2t-3)F+2(2t^2-t-3)(t-3)\\
  &=-4(t-1)P(t)=0 .
\end{aligned} \tag{8}
$$
The first line uses $(D-A)(2t^2+t-6)-7=(2t+5)P(t)$.

**Five points.** Now $(B-A)^{-1},(B-C)^{-1},(B-D)^{-1},(B-E)^{-1}$ are $D,-t,C,-1/3$ respectively. This gives the following values.

| $i$ | Columns with $B$ | $3J_i(B)$ |
|---|---|---:|
| $1,2$ | $ABE,BCD,BDE$ | $2t-2$ |
| $3$ | $ABC,BDE,BDE$ | $1-2t-t^2$ |

Consequently
$$
3\sum_i w_iJ_i(B)
 =7(2t-2)+2(4-t^2)(3-4t-t^2)
 =2(t+5)P(t)=0. \tag{9}
$$

### Two moments fix the last two values

The difference $g-f$ vanishes at $A,E$ and has only two possible interior breaks $y<z$. These are $B,D$ for the pentagon and $C,D$ for the heptagon. Hence
$$
g-f=\alpha T_{Ayz}+\beta T_{yzE}.
$$
Indeed, the two functions on the right are positive at $y,z$ respectively and vanish at the other interior knot. Both integrate to $1$. Since $\mathbb E\lambda_r=1/3$, their means are $(A+y+z)/3$ and $(y+z+E)/3$, differing by $(E-A)/3>0$. By (3) and the permutation, $g$ has mean zero, as does $f$. The vanishing integral and first moment of $g-f$ now force $\alpha=\beta=0$. This proves $g=f$ on the entire interval.

## 4. Coupling the vertical coordinates

We give the details of the interval coupling for measurability. Let $\ell_i=h(U_i)$, and take the first index $j$ attaining the maximum $L$. By (4), $L>0$. Start with two empty groups. In index order assign each remaining length to the group with the smaller running total, choosing the first group in a tie. The final totals $S,T$ satisfy
$$
|S-T|\le L\le S+T .
$$
The right inequality follows from (4). For the left inequality, observe that adding a length $a$ changes the absolute difference $d$ to $|d-a|\le L$ by induction.

Put $u=(L^2+S^2-T^2)/(2L)$ and $v=\sqrt{S^2-u^2}$. The triangle inequalities make the square root real. Set $b_j=(-L,0,0)$. Split $(u,v,0)$ and $(L-u,-v,0)$ among the respective groups in proportion to their lengths $\ell_i$, assigning zero vectors to a group of zero total. This gives a measurable choice of the $b_i$ with $\|b_i\|=\ell_i$ and $\sum_i b_i=0$.

On the same product space take a single $Z$ uniform in surface area on the unit sphere $S^2$ and independent of all previous draws. Put $V_i=b_i\cdot Z$. Conditional on all the $U_i$, rotational invariance and the spherical zone area element $2\pi\,dz$ make $V_i$ uniform on $[-\ell_i,\ell_i]$, with a point mass at zero when the length vanishes. This conditional law depends on the horizontal coordinates only through $U_i$. Since $\Pr(U_i=E)=0$, each $(U_i,V_i)$ has density almost everywhere inside the transformed region given by
$$
\frac{f(x)}{2h(x)}=\frac1{kt}.
$$
The density is zero outside, with no additional boundary mass. Using the same $Z$ gives $\sum_i V_i=0$. Rotate $(U_i/t,V_i\tan\theta)$ back to the original orientation to obtain the required $X_i$. $\square$

## 5. Consequence for all regular polygons

For a fixed $P_k$, put a zero-sum coupling of size $a$ and one of size $b$ side by side on a product space to obtain one of size $a+b$. See Kulhia's [Remark 81 in v2](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=56).

The unconditional results in [Corollary 96(a), (b), (d) and its proof](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=68) cover every pair $k\ge3$, $n\ge3$ outside $(5,3),(5,4),(7,4),(7,5),(7,8)$. In particular they cover the pentagon for all $n\ge5$ and the heptagon for $3,6,7$ and all $n\ge9$. We account for the five exceptions individually.

- The [previous public construction](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/blob/c22a85bda6fcce8500b37d953d87fca6bf6414d4/docs/regular-pentagon.md) gives $(5,3)$.
- The theorem here gives $(5,4),(7,4),(7,5)$.
- For $(7,8)$ concatenate two heptagon couplings of size four. Alternatively combine size three from Corollary 96(a) with size five above.

This proves the stated consequence for planar regular polygons and $n\ge3$. The general convex-body question in Ruodu Wang's [*Current Open Questions in Complete Mixability*, §2.5, Open Problem 5, p. 14 of the linked PDF](https://sas.uwaterloo.ca/~wang/papers/2015Wang-PS.pdf#page=14) is outside this conclusion.

## 6. Relation to earlier work

**Numerical and unconditional results.** Jaakko Kulhia's [first version](https://zenodo.org/records/24612597) already stated the affirmative conclusion for all regular polygons in the abstract and [Corollary 96](https://zenodo.org/records/24612597/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies.pdf#page=67). The argument for the cases in question relied on numerical calculations, as discussed on [pp. 123–124](https://zenodo.org/records/24612597/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies.pdf#page=123). In the [revised version](https://zenodo.org/records/25421222), [Theorem 95](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=67) gives sufficient conditions. Condition (21) fails for the four cases in Corollary 96(c). Condition (22) requires pointwise control throughout the unit disk. [Table 15](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=124) reports positive margins at two resolutions for the four cases, and [p. 126](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=126) explains the lack of rigorous bounds on quadrature and discretization errors. The [formalization statement](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=140) and [unconditional Lean declarations](https://github.com/jaakkokulhia/mixes-lean/blob/c73d21a893530a7244fbc9627ce8f63fa938827e/Mixes/PolyFinal.lean#L26-L54) retain the exclusions. [Remark 107](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=75) and [Table 17](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=127) also describe lattice experiments with conditioned products, including size eight in the heptagon. Size eight has no separate row in Table 15. The direct couplings here do not verify (22) or establish the existence of conditioned products.

**Slices and intervals.** Direct precedents for this slicing approach are Kulhia's [Remark 72 in v1](https://zenodo.org/records/24612597/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies.pdf#page=50) and [Table 12](https://zenodo.org/records/24612597/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies.pdf#page=120), and in v2 [Remark 41](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=34), [Theorem 62, equation (16)](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=44) and [Remark 72](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=51). The [fourth check in §29 of v2](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=121) compares the minimum marginal discrepancy on fixed-sum grids with and without the chord constraint for the regular pentagon and other examples. [Table 12](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=122) deals with triples, and the text reports coarser grids for sizes four and five. For the criterion for intervals of positive length see [B. Wang and R. Wang, Theorem 3.1 in the authors' manuscript](https://www.math.uwaterloo.ca/~wang/papers/2015Wang-Wang-MOR.pdf#page=10). For degenerate intervals see [A. P. Zimin, Definitions 2.2.1 and 2.2.3, Proposition 3.1.3 and Corollary 3.1.4](https://arxiv.org/pdf/2010.07263v1#page=13). For a radial construction for three equal intervals see [M. Knott and C. Smith, §5.1, equation (2)](https://www.sciencedirect.com/science/article/pii/S0047259X06000145). Section 4 adapts the grouping, triangle and common spherical projection in Kulhia's [Lemma 1 in v2](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=10), using incremental grouping. Random permutation also appears in [Algorithm 11, step 4](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=15).

**Triangles and barycentric coordinates.** Cyril Grunspan treats balanced triangle tables, shared barycentric coordinates, weighted selection, random permutation and matching of area densities in [v1, §4.1, Propositions 4.2–4.3](https://zenodo.org/records/24974129/files/melanges_complets_quadrilateres.pdf#page=17), and in v2 [Definition 3.3 and Lemma 3.4](https://zenodo.org/records/25563853/files/melanges_complets_quadrilateres.pdf#page=4) and [§8, Proposition 8.1 and Remark 8.2](https://zenodo.org/records/25563853/files/melanges_complets_quadrilateres.pdf#page=11). His explicit tables concern quadrilaterals. For background on projections of a uniform simplex law see [J.-L. Marichal, §6.2](https://arxiv.org/pdf/2612.27755#page=16).

This note reuses scalar projections, the two-moment argument and chord coupling from the [three-point pentagon note in this project](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/pull/1). [Earlier public material credited there to Liuning Peng](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/blob/a29dd4527cfffee9dfd78d09b60e3bc2bfa0a5dd/README.md) uses [triangle mixtures with permutation](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/blob/a29dd4527cfffee9dfd78d09b60e3bc2bfa0a5dd/docs/TRIANGLE_CERT.md#L6-L15), [weighted matrices for levels](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/blob/a29dd4527cfffee9dfd78d09b60e3bc2bfa0a5dd/docs/ASYMMETRIC_BIPYRAMID_21.md#L18-L44) and common spherical projections for the [half-disk](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/blob/a29dd4527cfffee9dfd78d09b60e3bc2bfa0a5dd/docs/HALF_DISK.md#L13-L20) and [monotone profiles](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/blob/a29dd4527cfffee9dfd78d09b60e3bc2bfa0a5dd/docs/MONOTONE_PLANE.md#L18-L22). The [two earlier pentagon certificates](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/blob/a29dd4527cfffee9dfd78d09b60e3bc2bfa0a5dd/docs/PENTAGONS.md#L5-L10) concern other shapes.

## Contributions and scope of checking

OpenAI Codex designed the row patterns for these three cases, used programs to select arrangements and weights, derived the exact density identities and half-height bounds on the full support, and wrote both language versions and the checking script. Exploratory screening used floating point. The proof uses exact identities and inequalities and can be checked by hand. The script reads the table and separately checks the algebra and densities at all knots. No human authorship is assigned. No claim of priority, human peer review or Lean verification is made.
