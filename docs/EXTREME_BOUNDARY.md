# 无光滑性假设的边界卷积与局部判据

背景为 [Wang 问题 5](https://arxiv.org/abs/1411.6190)。相关先验包括 [Shmalo 的一般线性上界](https://doi.org/10.5281/zenodo.25308811)、Boulden 关于中心对称体的[多份结果](https://doi.org/10.5281/zenodo.25053084)和[平面三份结果](https://doi.org/10.5281/zenodo.25027076)，以及 [Grunspan 的平面四边形工作](https://doi.org/10.5281/zenodo.25563853)。

给重心零凸体 \(K\subset\mathbb R^d,\ d\ge2\)，记 \(\Sigma=\partial K\)，\(d\sigma(u)=u\cdot N(u)\,dS(u)\)，\(N\) 为几乎处处定义的外单位法向。记 \(E={\rm ext}\, K\)（极点集为 Borel 集，因为非极点按线段长度下界分成可数个紧集）。以下 \(n=q+1\ge d+1\)。

**定理。** 若 \(\sigma(\Sigma\setminus E)=0\)，则以下四项等价。

1. 存在 \(K\) 的 Hausdorff 邻域，其中每个凸体的均匀律都 \(n\) 完全混合。
2. \(K\) 可混合，且 CAP_RIGIDITY.md 的 \(L^1\) 等号刚性成立。
3. 有相对零和截面体积上下有严格正常数界的耦合密度。
4. 存在 POSITIVE_GRID.md 的一份有理证书，严格夹住 \(K\)。

因此任意严格凸体即使边界有尖点也适用。特别地，若没有这样的证书，则任意近处都有有理多面体反例。这里的第 1 项只问附近凸体自身的均匀律。已有各文给出 \(2\Leftrightarrow3,\ 2\Leftrightarrow4,\ 2\Rightarrow1\)，因为 \(-K/q\subset{\rm int}\,K\) 由 CAP_RIGIDITY.md 第 2 节成立（接触会给出正面积的平底，底的相对内部均非极点）。现证明 \(1\Rightarrow2\)。

## 一、任意凸体的边界卷积都有足够大的绝对连续部分

不要求极点假设。对任意 \(k\ge2\)，
\[
                dx|_{{\rm int}(kK)}\ll \sigma^{*k}.              \tag{1}
\]
这里 \(kK\) 为同缩，允许右端有奇异部分。

先证 \(k=2\)。对 \(p\in{\rm int}\, K\)，写
\(u_p(\omega)=p+r_p(\omega)\omega\in\Sigma\)，\(\omega\in S^{d-1}\)。函数 \(r_p\) 正且 Lipschitz，因为倒数为含内球的 \(K-p\) 的规范。\(u_p\) 双 Lipschitz，逆映射为径向投影。故球面面积与按此参数化的 \(\sigma\) 双向有界比较，因 \(u\cdot N(u)\) 夹在原点内外球半径之间。特别是 \(\sigma(B(v,t))\ge c t^{d-1}\) 对 \(v\in\Sigma\) 和充分小的 \(t>0\) 成立，常数可统一。

奇函数 \(D(\omega)=r_p(\omega)-r_p(-\omega)\) 在每条大圆上有零点。由 Lipschitz 性，每条大圆上 \(|D|\le t/2\) 的弧长比例至少 \(c_p t\)，常数可取与大圆无关。对随机正交旋转的大圆作平均，球面上的比例也有该下界（\(d=2\) 直接用圆）。对这些方向取第一点 \(u_p(\omega)\)，第二点在 \(u_p(-\omega)\) 的 \(t/2\) 邻域，和距离 \(2p\) 至多 \(t\)。故
\[
                  (\sigma*\sigma)(B(2p,t))\ge c'_p t^d .
\]
由有限测度的 Lebesgue 微分定理，其绝对连续部分的密度在 \({\rm int}(2K)\) 几乎处处严格正，得 (1)。

归纳时固定 \(z=kp,\ p\in{\rm int}\,K\)。取距 \(p\) 最近的边界点 \(u\)，因 \(k\ge3\)，\(p+(p-u)/(k-1)\in{\rm int}\,K\)。故 \(z-v\in{\rm int}((k-1)K)\) 对某个正 \(\sigma\) 测度的 \(v\) 邻域成立。把上一步的绝对连续部分再与 \(\sigma\) 卷积，由平移和 Fubini，其密度对几乎所有这样的 \(z\) 都严格正。归纳得证。

## 二、极点处一阶径向削切

若 \(0\le\phi\le1\) 连续于 \(\Sigma\)，取
\[
             L_t={\rm conv}\{(1-t\phi(v))v:v\in\Sigma\}.
\]
有 \((1-t)K\subset L_t\subset K\)，由支持函数立得。写 \(b_t(u)u\in\partial L_t\)。在每个极点 \(u\) 上，
\[
                     (1-b_t(u))/t\longrightarrow\phi(u).          \tag{2}
\]
事实上，一边由生成点给出 \(b_t(u)\ge1-t\phi(u)\)。反向将 \(b_t(u)u\) 表成至多 \(d+1\) 个生成点的凸组合。沿任意趋零序列取子列使点和权重都收敛。极限中每个正权点都等于 \(u\)。取 \(u\) 的任一支撑泛函 \(l\)，归一化为 \(l(u)=1\)，则
\[
  \frac{1-b_t(u)}t
      \ \ge\sum_j \alpha_j\phi(v_j)l(v_j)\longrightarrow\phi(u),
\]
因 \(\sum_j\alpha_j l(v_j)\le1\)。故 (2) 成立。极点假设与支配收敛说明 \(L_t\) 与径向比例 \(1-t\phi(u)\) 的星形体对称差体积为 \(o(t)\)。

设 \(f\in L^1(K)\) 积分为零，在零和截面上 \(\sum f\ge0\) 几乎处处。它有界：对第一个分量给定 \(x\)，其他分量在 \(-x/q\) 周围取 EXPLICIT_REPAIR.md 第 2 节的零和扰动。该条件律对其余自由行绝对连续，各伙伴密度一致有界，故 \(f(x)\ge-C\|f\|_1\) 几乎处处。由第 1 项在 \(K\) 上的耦合取等号（DUAL_RIGIDITY.md 的 Lebesgue 点观察），得 \(f\le qC\|f\|_1\) 几乎处处。

取一列 \(t\downarrow0\)，使边界函数
\[
             g_t(u)=t^{-1}\int_{1-t}^1 f(ru)r^{d-1}\,dr
\]
在 \(L^\infty(\sigma)\) 弱星趋于 \(g\)。现有 \(g(u)\le a\cdot u\) 几乎处处，对某个向量 \(a\)。细节如下。以 \(z_t\) 记 \(L_t\) 的重心，(2) 给出
\[
    z_t=-t |K|^{-1}\int u\phi\,d\sigma+o(t).
\]
取 \(r_0B_2\subset K\)，则 \((L_t-z_t)/(1+|z_t|/r_0)\subset K\) 且重心为零，与 \(L_t\) 对称差为 \(O(|z_t|)\)，由共同内外球和支持函数比较即得。按第 1 项该体对充分小 \(t\) 可混合，积分对偶不等式得其上 \(f\) 积分非负。故
\(\int_{K\setminus L_t} f\le C_1 |z_t|\)。
将 \(\phi\) 先连续逼近任意可测集 \(D\) 的指示（固定连续近似后再令 \(t\to0\)），误差至多
\(t\|f\|_\infty\|\phi-{\bf1}_D\|_1+o(t)\)，从而
\(\int_D g\,d\sigma\le C_2|\int_D u\,d\sigma|\)。
由无原子性，在共同简单函数分割的各小片选取恰当测度的子集，可将指示替换为任意 \([0,1]\) 权，再延拓至非负可积权。对 \(|a|\le C_2\) 作有限维分离，得同一个 \(a\) 对所有非负权满足 \(\int(g-a\cdot u)\psi\,d\sigma\le0\)（详见 DUAL_RIGIDITY.md 中 (C) 后的紧性论证）。这就给出所需边界上界。

## 三、使用共同半径传回体内

令 \(S(u_1,\dots,u_q)=-\sum u_i\)。由 (1) 与 \(-K/q\subset{\rm int}\,K\)，\(S_\#\sigma^q\) 在 \({\rm int}\,K\) 上的绝对连续部分与体积等价。删去支撑其奇异部分的一个体积零集 \(Z\)。任取在 \(S^{-1}({\rm int}\,K\setminus Z)\) 外为零的非负有界可测权 \(W\)。对 \(r\in[1-t,1]\) 积分
\[
                  W(u)\left[f(rS(u))+\sum_i f(ru_i)\right]\ge0
\]
所用测度为 \(d\sigma^q\, r^{d-1}dr/t\)。这是合法的：各个 \(ru_i\) 在此平均下都对体积绝对连续，\(rS(u)\) 亦然，故逐行是内点 Lebesgue 点几乎必然，**无需**整个元组的联合律绝对连续。

第二项直接按弱星收敛换成 \(\sum_i g(u_i)\)。第一项中 \(S_\#(W\sigma^q)\) 有 \(L^1\) 密度，此密度的同缩在 \(L^1\) 连续，配合 \(f\) 有界即可令 \(r\to1\)。用 \(W\) 的任意性得 \(f(S(u))\ge-\sum_i g(u_i)\ge a\cdot S(u)\) 几乎处处。因此 \(f(x)\ge a\cdot x\) 对体积几乎处处成立。由重心和积分同为零知等号成立，证明第 2 项。若第 1 项失败，利用均匀可混合性在凸体 Hausdorff 极限下闭以及有理多面体稠密，即得所述邻近反例结论。□

**界限。** (1) 对多面体也成立，但 (2) 不能直接推广到非极点。定理没有无条件证明第 1 项。
