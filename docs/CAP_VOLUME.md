# 扇形协方差接近奇异的区域只有 O(t^d) 体积

背景为 [Wang 问题 5](https://arxiv.org/abs/1411.6190)。相关先验包括 [Shmalo 的一般线性上界](https://doi.org/10.5281/zenodo.25308811)、Boulden 关于中心对称体的[多份结果](https://doi.org/10.5281/zenodo.25053084)和[平面三份结果](https://doi.org/10.5281/zenodo.25027076)，以及 [Grunspan 的平面四边形工作](https://doi.org/10.5281/zenodo.25563853)。

**定理。** 令 \(K\subset\mathbb R^d\) 是有内点的重心零凸体，\(d\ge2\)，协方差为 \(\Sigma\)。记
\[
  A=\frac{d+2}{d}\Sigma,\quad W(v)=A-\frac{vv^t}{d^2},\quad
  \lambda(v)=\frac{\det W(v)}{\det A}
             =1-\frac{v^t\Sigma^{-1}v}{d(d+2)}.
\]
对 \(v\in K\)，有 \(0\le\lambda(v)\le1\)。存在只依赖维数的 \(C_d,N_d\)，对任意 \(0<t\le1\)，
\[
      \Sigma^{-1/2}\{v\in K:\lambda(v)\le t\}
           \ \subset\ \text{至多 }N_d\text{ 个半径 }C_d t\text{ 的球之并}.
                                                                     \tag{1}
\]
从而
\[
           |\{v\in K:\lambda(v)\le t\}|/|K|\le C'_d t^d.           \tag{2}
\]
单纯形给出阶数 \(t^d\)，不能一致提高幂次。此处并不要求 \(K\) 有接触点，也不要求严格凸或光滑。

## 证明

可逆线性变换下 \(\lambda\) 不变，故作各向同性归一化 \(\Sigma=I\)。写 \(R=\sqrt{d(d+2)}\)，由 CAP_RIGIDITY.md 的扇形概率公式，\(\nu_v\) 为
\[
 d\nu_v(x)=\frac{(x-v)\cdot N(x)}{d|K|}\,dS(x)
\]
且有均值 \(-v/d\)，协方差 \(W(v)\)。因 \(W(v)\succeq0\) 有 \(|v|\le R\)，非负性得证。又 \(B(0,1/R)\subset K\)，这是因为每个单位方向的投影 \(Y\) 均值零、方差 1，若上端为 \(b\)，则 \(\mathbb E[(Y+R)(b-Y)]=Rb-1\ge0\)。

取 \(0<t\le1/2\)，设 \(\lambda(v),\lambda(w)\le t\)，令 \(e_v=v/|v|,\ e_w=w/|w|\)。证明只要
\[
                       |e_v-e_w|\le 1/(8d),                        \tag{3}
\]
就有 \(|v-w|\le C_d t\)。设
\[
                 S=\{x\in\partial K:e_v\cdot x\ge-R/(8d)\}.
\]
对 \(z=v,w\) 和 \(x\in S\)，均有 \(e_z\cdot x\ge-R/(4d)\)，而 \(\nu_z\) 在此方向的均值为 \(-|z|/d\le-R/(\sqrt2 d)\)，方差为 \((d+2)\lambda(z)/d\)。由 Chebyshev 有
\[
                              \nu_v(S)+\nu_w(S)\le C_1(d)t .
\]
两扇形概率的密度之差对顶点是精确线性的，故
\[
       \frac1{d|K|}\int_S |(w-v)\cdot N(x)|\,dS(x)
                   \le\nu_v(S)+\nu_w(S)\le C_1(d)t .              \tag{4}
\]
若 \(v\ne w\)，取 \(u=\pm(w-v)/|w-v|\)，符号使 \(e_v\cdot u\ge0\)。从 \(u^\perp\) 中半径
\(r=\min(1/(2R),R/(16d))\) 的原点圆盘内每一点沿 \(u\) 作射线，出射点必在 \(S\)。因此 \(S\) 向 \(u^\perp\) 的正交投影覆盖此圆盘。由表面投影面积公式，
\[
                       \int_S |u\cdot N(x)|\,dS(x)
                               \ge |B^{d-1}(0,r)|.
\]
与 (4) 及 \(|K|\le|B^d(0,R)|\) 合并即得 \(|v-w|\le C_d t\)。

用只依赖 \(d\) 的有限个直径至多 \(1/(8d)\) 的小片覆盖单位球面。在每个非空片所对应的近奇异集合选一个代表，(3) 的结论即给 (1)。较大的 \(t\) 直接用外球，(2) 再用内球得到。

在单纯形顶点 \(v\) 附近写 \(x=(1-s)v+s z\)，\(z\) 在对面底面上。由 AC_COUPLING.md 第 3 节 \(\lambda(x)\asymp s\)，而高度至多 \(s\) 的帽体积为总量的 \(s^d\) 倍，故幂次最优。□

**用于耦合的统一推论。** 在具有共同内外球的重心零凸体族上，\(A\) 的谱有共同正下界和有限上界。若给定一行 \(z\) 的密度一致有界，另外 \(d\) 行按
\[
                    -z/d+W(z)a_j,\qquad \sum_{j=1}^d a_j=0
\]
取值，且自由参数 \(a_1,\ldots,a_{d-1}\) 给定 \(z\) 后的联合密度一致有界，则所得零和测度的联合密度 \(G\) 相对于前 \(d\) 行自由体积有统一弱 \(L^{1+d/(d-1)}\) 界。事实上，Jacobian 为 \((\det W(z))^{d-1}\)，所以 \(G>L\) 要求 \(\lambda(z)\le C L^{-1/(d-1)}\)。由 (2) 及 \(z\) 的边缘上界，此集合的联合质量至多 \(C' L^{-d/(d-1)}\)，再除以 \(L\) 即得。参数可限制于足够小的共同球，此时各伙伴均在 \(K\) 内，由对 \(\nu_z\) 作非负仿射加权即可验证。
