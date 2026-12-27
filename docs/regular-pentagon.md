# A zero-sum coupling of three uniform points in a regular pentagon

**Theorem.** Let $P$ be a regular pentagon of inradius one centered at the origin. There is a joint law of $X_1,X_2,X_3$ with each marginal equal to normalized area on $P$ and with $X_1+X_2+X_3=0$ almost surely.

We first couple the positions of three parallel chords. The coupling has to do two things at once. Each position must have density proportional to chord length, and the three lengths must satisfy the triangle inequalities. Once the lengths close up, projecting the three directed sides of the triangle onto a common random direction produces the uniform coordinates along the chords.

## Coordinates

Put
$$
 m=1/\sqrt5,\qquad t=(\sqrt5-1)/2,\qquad
 a=(3m-1)/2,\qquad c=(1+m)/2.
$$
Then $0<a<m<t<c<1$ and
$$
 t^2=1-t,\quad ct=m,\quad ct^2=1-c,\quad
 1+2a=t+c=3m,\quad 1/t+1/c=3.
$$

Rotate the pentagon so that a vertex lies on the positive horizontal axis. Its circumradius is $R=\sec 36^\circ=2t$. With $H=R\sin72^\circ$, the vertices are $(R,0)$, $(t^2,\pm H)$ and $(-1,\pm tH)$, since $2\cos72^\circ=\sin36^\circ/\sin72^\circ=t$. The affine change of coordinates $(u,v)=(m(x+1),y/H)$ sends the center to $(m,0)$ and the pentagon to
$$
 D=\{(u,v):0\le u\le1,\ |v|\le h(u)\},\qquad
 h(u)=\begin{cases}
 t(1+u)&0\le u\le t,\\
 (1-u)/t^2&t\le u\le1.
 \end{cases}
$$
Indeed, $m(1+R)=1$ and $m(1+t^2)=t$. Since $\int_0^1h(u)\,du=(1+t^2)/2=1/(2c)$, normalized area on $D$ induces horizontal density $f=2ch$ on $[0,1]$. Its mean is $m$ by the centroid of $P$.

## The horizontal coupling

Use the following three matrices with the probabilities in the same order.
$$
 M_1=\begin{pmatrix}1&a&a\\0&t&c\\0&c&t\end{pmatrix},
 \qquad M_2=\begin{pmatrix}a&a&1\\0&t&c\\0&c&t\end{pmatrix},
 \qquad M_3=\begin{pmatrix}a&a&1\\0&c&t\\t&0&c\end{pmatrix},
$$
$$
 (p_1,p_2,p_3)=(m,\,3/5-m,\,2/5).
$$
Here $p_2=2ma>0$ and the probabilities sum to one. Independently of the selected matrix $M$, take $\lambda$ uniformly with respect to area on the simplex $\{\lambda\in[0,1]^3:\sum_r\lambda_r=1\}$. Apply an independent uniform permutation to the **three entries** of $\lambda^\top M$ to obtain $(U_1,U_2,U_3)$. The row sums give $\sum_i U_i=3m$ pointwise.

For a column with sorted entries $b<d<e$, the barycentric average has a triangular density $B_{b,d,e}$ supported on $[b,e]$, linear on each side of $d$ with values $0,2/(e-b),0$ at $b,d,e$. In fact, for $b\le u\le d$ the fraction of the simplex below level $u$ is $(u-b)^2/((d-b)(e-b))$, by the two ratios in which the level cuts the edges out of the minimum. The upper tail follows by cutting at the maximum. For the only repeated entries needed here, $B_{0,0,e}(u)=2(e-u)/e^2$ on $[0,e]$ and vanishes elsewhere, by the same upper-tail calculation. No column is constant, so there are no atoms.

Conditional on $M_j$, each output has the average density $g_j$ of its three columns. Taking the right limit at zero gives

| Matrix | Sorted columns | $g_j(0)$ | $g_j(a)$ |
|---|---|---:|---:|
| $M_1$ | $(0,0,1),(a,t,c),(a,t,c)$ | $2/3$ | $2(1-a)/3$ |
| $M_2$ | $(0,0,a),(a,t,c),(t,c,1)$ | $2/(3a)$ | $0$ |
| $M_3$ | $(0,a,t),(0,a,c),(t,c,1)$ | $0$ | $(2/3)(1/t+1/c)=2$ |

Thus $g=\sum_jp_jg_j$ satisfies
$$
 g(0)=2m=f(0),\qquad
 g(a)=2m(1-a)/3+4/5=m+3/5=f(a),\qquad
 g(1)=0=f(1).
$$
These are the only knot values we need to check. Both densities are continuous on $[0,1]$ and affine between consecutive knots $0,a,t,c,1$. Their difference is therefore a linear combination of $B_{a,t,c}$ and $B_{t,c,1}$, the two triangular densities peaking at the remaining knots. Each integrates to one and their means are $(a+t+c)/3$ and $(t+c+1)/3$ by symmetry of the simplex coordinates. Since these means differ and $g-f$ has zero integral and zero first moment, both coefficients vanish. For $g$, the mean follows from permutation symmetry and the constant sum. Hence $g=f$ exactly.

## Closing the chords

For any ordering $(u,v,w)$ of the three horizontal coordinates we have
$$
                         t^2|v-w|\le1-u. \tag{1}
$$
It suffices by convexity to check the rows in any order. For a permutation of $(1,a,a)$ either the left side is zero or the claim is $t^2(1-a)\le1-a$. For a permutation of $(0,t,c)$ the left side is at most $t^2c=1-c\le1-u$.

If all three coordinates are at most $c$, the half-lengths belong to $[t,1]$ since $h(0)=t$ and $h(c)=c>t$. They form a triangle because $2t>1$. Otherwise take $u>c$. Then $v+w=3m-u<t$, so both partners lie in the increasing part of the profile. By (1),
$$
 |h(v)-h(w)|=t|v-w|\le t\,h(u)\le h(u),
 \qquad h(u)\le1<2t\le h(v)+h(w).
$$
At $u=1$ the other two coordinates coincide. This covers the degenerate triangle too.

Write $l_i=h(U_i)$. Choose three vectors $b_i$ in $\mathbb R^3$ of lengths $l_i$ summing to zero. Explicitly, if $l_1>0$, set
$$
 d=\frac{l_3^2-l_1^2-l_2^2}{2l_1},\quad
 b_1=(l_1,0,0),\quad b_2=(d,\sqrt{l_2^2-d^2},0),\quad b_3=-b_1-b_2.
$$
The triangle inequalities give $|d|\le l_2$. If $l_1=0$, take $b_1=0$ and $b_2=-b_3=(l_2,0,0)$, since $l_2=l_3$. This is a Borel choice.

Take one independent point $Z$ uniformly on the unit sphere $S^2$ and put $V_i=b_i\cdot Z$. Given the horizontal triple, $V_i$ is uniform on $[-l_i,l_i]$ by rotation invariance and the sphere's area element $2\pi\,dz$ in the height coordinate. At zero length take $V_i=0$. This conditional law depends only on $U_i$, and $\sum_iV_i=0$ identically. Thus each $(U_i,V_i)$ has density $f(u)/(2h(u))=c=1/|D|$ on $D$ almost everywhere. The tip has zero probability. Undoing the affine change gives
$$
 X_i=(U_i/m-1,\ H V_i),\qquad \sum_i X_i=(3m/m-3,0)=(0,0).
$$
Rotation back to the initial orientation proves the theorem. $\square$

## Prior work and scope

This note treats only the regular pentagon with three copies in Ruodu Wang's [*Current Open Questions in Complete Mixability*, §2.5, Open Problem 5, p. 14 of the linked PDF](https://sas.uwaterloo.ca/~wang/papers/2015Wang-PS.pdf#page=14). The [first version of Jaakko Kulhia's preprint](https://zenodo.org/records/24612597) already stated a conclusion encompassing this case in the abstract and Corollary 96. It discussed the slicing approach and grid tests in Remark 72 (p. 50) and Table 12 (p. 120). The conclusion for this case relied on numerical calculations ([pp. 67–68](https://zenodo.org/records/24612597/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies.pdf#page=67) and [pp. 123–124](https://zenodo.org/records/24612597/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies.pdf#page=123)).

**Slicing and chord lengths.** The approach appears in [Remark 41](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=34) and [Theorem 62, condition (16)](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=44) of [Kulhia's revised preprint (v2)](https://zenodo.org/records/25421222). [Remark 72, pp. 50–51](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=51) singles out three copies of the regular pentagon. For this criterion it suffices to find a single level coupling with the prescribed marginals and constant sum for which the three chord lengths satisfy the triangle inequalities. [Section 29, fourth test and Table 12, pp. 121–122](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=122) reports linear programs comparing the minimum $L^1$ discrepancies between the target grid law and a marginal of a mixture of fixed-sum grid triples, with and without the chord constraint. The close agreement gives numerical evidence for this approach.

**Uniform intervals.** See [B. Wang and R. Wang, Theorem 3.1 in the authors' manuscript](https://www.math.uwaterloo.ca/~wang/papers/2015Wang-Wang-MOR.pdf#page=10) for the length criterion for intervals of positive length. For degenerate intervals treated as point masses see [A. P. Zimin, Definitions 2.2.1 and 2.2.3, Proposition 3.1.3, Corollary 3.1.4 and Theorem 4.2.3](https://arxiv.org/pdf/2010.07263v1#page=13). For a radial construction for three equal intervals see [M. Knott and C. Smith, §5.1, equation (2)](https://www.sciencedirect.com/science/article/pii/S0047259X06000145). In Kulhia's v2, [Lemma 1, pp. 10–11](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=10) already uses a common spherical direction to project a closed polygon to uniform interval variables. [Algorithm 11, step 4](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=15) also uses random permutation.

**A separate sufficient condition.** Kulhia's [Theorem 95, condition (22)](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=67) requires control of a density correction throughout the unit disk. [Table 15, p. 124](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=124) reports positive margins at two resolutions for this case. The [error discussion on p. 126](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=126) explains that the quadrature and discretization errors lack rigorous bounds. [Corollary 96(c)–(d) and Remark 97](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=68) discuss the numerical status of this case. The [formalization statement on p. 140](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=140) and the [corresponding Lean declaration](https://github.com/jaakkokulhia/mixes-lean/blob/c73d21a893530a7244fbc9627ce8f63fa938827e/Mixes/PolyFinal.lean#L26-L36) leave $(5,3)$ outside the unconditional result. See [Remark 81](https://zenodo.org/records/25421222/files/Explicit_Complete_Joint_Mixes_Monotone_Concave_Unimodal_Convex_Bodies_v2.pdf#page=56) for the pentagon with at least five copies. The present argument neither uses nor verifies condition (22).

**Tables and barycentric coordinates.** Cyril Grunspan describes balanced tables of triangles, shared barycentric coordinates, weighted selection, independent uniform permutation and matching of area densities in [v1, §4.1, Propositions 4.2–4.3](https://zenodo.org/records/24974129/files/melanges_complets_quadrilateres.pdf#page=17) and in v2, [Definition 3.3 and Lemma 3.4](https://zenodo.org/records/25563853/files/melanges_complets_quadrilateres.pdf#page=4) and [§8, Proposition 8.1 and Remark 8.2](https://zenodo.org/records/25563853/files/melanges_complets_quadrilateres.pdf#page=11). The explicit tables there treat quadrilaterals. Here the columns induce scalar piecewise linear densities, and the three half-lengths must also be compatible throughout the joint support. For background on affine projections of uniform simplex laws see [J.-L. Marichal, §6.2](https://arxiv.org/pdf/2612.27755#page=16).

The construction also reuses methods from [earlier public notes in this project, credited there to Liuning Peng](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/blob/a29dd4527cfffee9dfd78d09b60e3bc2bfa0a5dd/README.md), including [common barycentric coordinates and output permutation in triangle mixtures](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/blob/a29dd4527cfffee9dfd78d09b60e3bc2bfa0a5dd/docs/TRIANGLE_CERT.md#L6-L15), [weighted matrices for level variables](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/blob/a29dd4527cfffee9dfd78d09b60e3bc2bfa0a5dd/docs/ASYMMETRIC_BIPYRAMID_21.md#L18-L44), and common spherical projections for the [half-disk](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/blob/a29dd4527cfffee9dfd78d09b60e3bc2bfa0a5dd/docs/HALF_DISK.md#L13-L20) and [monotone profiles](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/blob/a29dd4527cfffee9dfd78d09b60e3bc2bfa0a5dd/docs/MONOTONE_PLANE.md#L18-L22). The [two earlier pentagon certificates](https://github.com/Magicalliuning/convex-body-complete-mixability-bounds/blob/a29dd4527cfffee9dfd78d09b60e3bc2bfa0a5dd/docs/PENTAGONS.md#L5-L10) concern different shapes.

This note supplies three pairings of two row types and their probabilities, with proofs of exact horizontal density matching and the chord constraint over the full support of the same continuous coupling. No priority claim is made for the question or methods.

## AI contributions and scope of checking

OpenAI Codex automatically generated the specific construction, proof, both language versions and accompanying checking script. A separate AI independently reviewed the mathematics in both earlier texts and checked the exact arithmetic. This revision preserves the mathematical text and script. The script tests algebraic and subdivision conditions. The full proof is in the text. No human authorship is assigned, and no human peer review or Lean verification is claimed.
