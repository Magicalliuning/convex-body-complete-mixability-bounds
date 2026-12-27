# 不等权单纯形的联合混合及分变量等号刚性

背景为 [Wang 问题 5](https://arxiv.org/abs/1411.6190)。相关先验包括 [Shmalo 的一般线性上界](https://doi.org/10.5281/zenodo.25308811)、Boulden 关于中心对称体的[多份结果](https://doi.org/10.5281/zenodo.25053084)和[平面三份结果](https://doi.org/10.5281/zenodo.25027076)，以及 [Grunspan 的平面四边形工作](https://doi.org/10.5281/zenodo.25563853)。

令 \(m\ge2\)，\(T=\{z\in\mathbb R^m:z_j\ge0,\ \sum_j z_j=1\}\)，\(\mu=U(T)\)，\(c={\bf1}/m\)。给定正数 \(l_1,\ldots,l_n\)，令 \(\alpha_i=m l_i/\sum_h l_h\)，于是 \(\sum_i\alpha_i=m\)。

**定理。** 存在每行 \(Z_i\sim\mu\) 且
\[
               \sum_i l_i (Z_i-c)=0
        \quad\Longleftrightarrow\quad \sum_i\alpha_i Z_i={\bf1}   \tag{1}
\]
的联合律，当且仅当 \(\max_i\alpha_i\le1\)。进一步，若所有 \(\alpha_i<1\)，对任意 \(f_i\in L^1(T,\mu)\) 有
\[
 \left.
 \begin{array}{l}
    \sum_i\int f_i\,d\mu=0,\\
    \sum_i f_i(z_i)\ge0\quad\text{在 (1) 的内部截面几乎处处}
 \end{array}\right\}
 \quad\Longrightarrow\quad
        f_i(z)=\alpha_i a\cdot(z-c)+b_i\quad\mu\text{-a.e.},
                         \quad\sum_i b_i=0.                       \tag{2}
\]
这里截面测度是用任意 \(n-1\) 个自由向量给定的 Lebesgue 测度，换行只改变常数。条件与结论对同一非退化单纯形的平移和公共可逆线性变换同样有效。此处不要求各 \(f_i\) 相同。

## 1. 需要并构造加权标架

必要性来自任一坐标 \(Z_{ij}\) 的本质上确界是 1，而 \(\alpha_i Z_{ij}\le1\)。若 \(\max\alpha_i\le1\)，则 \(n\ge m\)。当 \(n=m\) 时各权相等，取正交基。先在 \(n>m,\ \max\alpha_i<1\) 的情形构造两两不共线的复单位向量 \(v_i\)，满足
\[
                            \sum_i\alpha_i v_i v_i^*=I_m .         \tag{3}
\]
取实 Vandermonde 列 \(u_i=(1,t_i,\ldots,t_i^{m-1})^t\)，\(t_i\) 互异。令
\[
 B(s)=\sum_i e^{s_i}u_i u_i^t,\qquad
                  \Phi(s)=\log\det B(s)-\sum_i\alpha_i s_i.
\]
在 \(\sum_i s_i=0\) 上使 \(\Phi\) 极小。Cauchy–Binet 给
\[
       \det B(s)=\sum_{|J|=m}c_J\exp\big(\sum_{i\in J}s_i\big),
                         \qquad c_J>0.
\]
向量 \(\alpha\) 在超单纯形 \(\{a:0\le a_i\le1,\sum a_i=m\}\) 的相对内部。该多面体顶点恰为 \(m\) 子集的指标向量，因为两个非整坐标可相反扰动，仅一个非整坐标不可能。故在上述零和空间内，
\(\max_{|J|=m}\sum_{i\in J}s_i-\alpha\cdot s\ge c_0|s|\)，其中 \(c_0>0\)。这给出强制增长。严格凸性来自对数指数和的二阶导为各子集和的带正权方差，若所有子集和相等则该零和方向为零。极小点唯一且随 \(\alpha\) 连续（在内点附近增长常数可统一取正，取子列极限即可）。

一阶条件及 \(\Phi(s+t{\bf1})=\Phi(s)\) 给
\(e^{s_i}u_i^t B(s)^{-1}u_i=\alpha_i\)。因此
\(v_i=e^{s_i/2}B(s)^{-1/2}u_i/\sqrt{\alpha_i}\)
满足 (3)，均为单位，且两两不共线。取 Haar 均匀酉矩阵 \(U\)，置 \(Z_{ij}=|(Uv_i)_j|^2\)。由 (3) 得 (1)，单边缘为 \(\mu\)，这是复球面模平方的均匀单纯形律，亦见 SIMPLEX_INVERSE.md 第 1 节。非严格的权可由严格权向均匀权稍作插值后取紧性极限得到。严格权构造随参数可测。

## 2. 把可积等号函数转成多项式

先设 \(m\ge3\)。如 DUAL_RIGIDITY.md 的 Lebesgue 点论证，在 (1) 的齐次切空间以紧支撑平滑核同时扰动，任意一行的增量有满维有界密度。故几乎处处不等式可以对所有坐标为内点 Lebesgue 点的元组使用，从而在第 1 节构造的耦合上几乎必然为等号。

写 \(t_{ij}=|v_i^*v_j|^2<1\) 对 \(i\ne j\)。条件于第 \(i\) 行，另一行的转移算子为 SIMPLEX_INVERSE.md 第 1–2 节的 \(Q_{t_{ij}}\)。这里不作标签重排，逐对使用同一酉不变性计算即可。把单纯形上的次数至多 \(\ell\) 的多项式空间记为 \(\mathcal P_\ell\)，令 \(\mathcal V_\ell=\mathcal P_\ell\ominus\mathcal P_{\ell-1}\)。该算子自伴，在 \(\mathcal V_\ell\) 上乘标量 \(p_\ell(t)\)。特别由该文第 4 节的模长界，若 \(t<1\)，有
\[
   |p_\ell(t)|\le\mathbb E\left[(t+(1-t)|D|^2)^\ell\right]<1
                \quad(\ell\ge1),\qquad
                  \lim_{\ell\to\infty}p_\ell(t)=0,                \tag{4}
\]
式中期望指对括号的 \(\ell\) 次幂取期望，\(D\) 为复 \(m-1\) 维单位球面点第一坐标，\(|D|<1\) 几乎必然。

对任一 \(P\in\mathcal V_\ell\)，将等式 \(\sum_i f_i(Z_i)=0\) 乘以 \(P(Z_j)\) 再取期望。由于 \(P\) 有界，\(f_i\) 只需可积。得
\[
                 a_j+\sum_{i\ne j} p_\ell(t_{ij}) a_i=0,
                         \qquad a_i=\int f_i P\,d\mu .
\]
由 (4) 及有限的行数，对所有充分大的 \(\ell\) 该矩阵严格对角占优，故所有 \(a_i=0\)。于是每个 \(f_i\) 几乎处处等于一个有限次多项式：减去低次的有限正交展开后，所得有符号测度对每个多项式积分为零，而多项式在紧单纯形连续函数中一致稠密。这个步骤没有预设 \(L^2\) 正则性，也不要求小次数的矩阵可逆。

## 3. 利用原不等式的一阶条件

换成多项式代表，原不等式因连续性在内部截面处处成立，仍在同一耦合上几乎必然等号。令梯度在 \(\sum_j z_j=1\) 的仿射空间中取值。对任意两行 \(i\ne j\)，分别加 \(h/\alpha_i,-h/\alpha_j\)，其中 \(\sum h_j=0\)，在内部等号点作双向微扰。由极小性，
\[
              \nabla f_i(Z_i)/\alpha_i=\nabla f_j(Z_j)/\alpha_j
                                  \quad\text{a.s.}
\]
两边每个标量分量记作 \(g_i(Z_i),g_j(Z_j)\)，条件期望给 \(g_i=Q_{t_{ij}}g_j,\ g_j=Q_{t_{ij}}g_i\)。由 (4) 的严格界，非零次数的有限多项式分量均为零，故它们为同一常数。这就证明 (2)。

若 \(m=2\)，(1) 等价于不等长区间的零和耦合，严格权等价于严格多边形条件。PROFILE_NEIGHBORHOOD.md 第 2 节给出开集正密度耦合，各坐标投影覆盖相应的全部开区间。用缩放后的变量 \(\alpha_i(z_i-c)\)，把等号限制在各个开集内的等半径小球，PRODUCT_RIGIDITY.md 第 1 节的分变量等式给出球上仿射且斜率相同。每行开区间连通，因此各行整段仿射，任一局部等式又使各行斜率相同。这就得到 (2)。□

**下一步用途。** 临界情况下若某个单纯形截面沿一条轴按不同权缩放，这里的不等权构造允许各行仍有各自正确的条件均匀律。第 2、3 节还使全维刚性可由条件刚性和一维高度耦合拼合。
