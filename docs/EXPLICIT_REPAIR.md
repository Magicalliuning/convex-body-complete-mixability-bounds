# 显式几何级数右逆与总变差修补判据

背景为 [Wang 问题 5](https://arxiv.org/abs/1411.6190)。相关先验包括 [Shmalo 的一般线性上界](https://doi.org/10.5281/zenodo.25308811)、Boulden 关于中心对称体的[多份结果](https://doi.org/10.5281/zenodo.25053084)和[平面三份结果](https://doi.org/10.5281/zenodo.25027076)，以及 [Grunspan 的平面四边形工作](https://doi.org/10.5281/zenodo.25563853)。

本稿针对有严格内含余量的零和问题。它给出不依赖谱隙或未知紧性常数的显式修补阈值。允许各行边缘不同，允许有符号余量含奇异部分。

## 1. 设置与结论

设 \(n=q+1\ge3,\ K\subset\mathbb R^d\) 为凸体，\(|x|\le R\) 于 \(K\)，且
\[
                  -K/q+\rho B_2\subset K,\quad \rho>0.
\]
记 \(\beta\) 为 \(K^n\) 的零和截面上按前 \(n-1\) 行计的体积；任意换一行补和得到同一测度。写 \(\lambda=dx|_K,\ v_d=|B_2|,\ s=\rho/(q-1)\)，取
\[
 M=\frac{(d+2)(d+4)(d+6)}{48 v_d s^d},\qquad
 L=M\left(\frac q{q+1}+
             \frac{30 R^2/s^2+12R/s}{q-1}\right),\qquad
                      C=n M^{q-1} L.                             \tag{1}
\]

**修补定理。** 给定 \(K\) 上非负有限测度 \(h_i\)，每份质量相同为 \(m\)，且 \(\sum_i\int x\,dh_i=0\)。存在支撑在零和截面、边缘逐行恰为 \(h_i\) 的有符号测度 \(\Gamma\)，满足
\[
                         \Gamma\ge-Cm\,\beta .                   \tag{2}
\]
更精确地，负部只需由有界的局部核补偿。如果 \(h_i\le D\,dx\)，还可取 \(\Gamma\le n M^{q-1}(D+Lm)\,\beta\)。在各行余量完全相同时，(1) 中的 \(12R/s\) 可删除。

**直接用法。** 若当前零和非负测度 \(\Pi\) 的边缘逐个不超过目标概率，目标总均值为零，且
\[
                \Pi\ge\epsilon\beta,\qquad
           m=1-\Pi(H)<\epsilon/C,                               \tag{3}
\]
则已有精确零和耦合，并有正下界 \((\epsilon-Cm)\beta\)。这里 \(H\) 指零和截面。对均匀目标，单行是否超过目标可由密度逐点上界检查。第 4 节进一步允许有超额边缘。

## 2. 平移核及其迭代

取概率密度
\[
                     b(x)=M(1-|x|^2/s^2)_+^3 .
\]
径向积分即得归一化。它为 \(C^2\)，函数、梯度、Hessian 算子范数的共同逐阶上界分别为 \(M,6M/s,30M/s^2\)（对球内多项式求导，边界连续）。独立取 \(q-1\) 个有此密度的向量，将负和作为第 \(q\) 个，再随机重排。所得 \(A_1,\ldots,A_q\) 和为零，各自模长至多 \(\rho\)，在自由 \(q-1\) 行上的联合密度至多 \(M^{q-1}\)。每项都有相同的偶密度
\[
             p=\frac{q-1}{q}\,b+\frac1q\,b^{*(q-1)}
\]
且上述逐阶上界不变。

定义线性算子 \(\Phi_i(\sigma)\)：首行 \(i\) 按有符号测度 \(\sigma\) 取 \(x\)，其余各行按 \(-x/q+A_j\) 填入，按对应核积分。所有坐标在 \(K\)，总和零。第 \(i\) 行的边缘为 \(\sigma\)，任一其他边缘为
\[
                     P\sigma(dy)=\int p(y+x/q)\,d\sigma(x)\,dy.
\]
算子保正且 \(P\) 在总变差范数下为压缩（范数至多 1）。记 \(\mathcal R=\sum_i\Phi_i(\lambda)\)，则
\(\mathcal R\le n M^{q-1}\beta\)。取 \(s\) 更小也可，把预留仅限于这些伙伴布局。

对于 \(j\ge1\)，\(P^j\sigma\) 的密度为
\[
                 \int p_j(y-(-1/q)^j x)\,d\sigma(x),
\]
其中 \(p_j\) 为 \(p\) 与其他概率的卷积，保留同样的导数界。若 \(\sigma\) 总质量为零，减去常数项得
\[
     \|P^j\sigma\|_\infty
           \le (6MR/s)q^{-j}\|\sigma\|_{\rm TV}.
\]
若一次矩也为零，再减去线性项得
\[
     \|P^j\sigma\|_\infty
           \le (15MR^2/s^2)q^{-2j}\|\sigma\|_{\rm TV}.              \tag{4}
\]
本文总变差指变差测度的总质量，概率差时至多 2。迭代后的无穷范数指其体积密度。关键是第二个衰减率比后面级数中增长的 \(q^j\) 快一阶。

记 \(\nu\) 为 \(P\) 的平稳概率。可直接取独立同密度 \(p\) 的 \(Z_j\) 并令 \(\nu\) 是 \(\sum_{j\ge0}(-1/q)^j Z_j\) 的分布。由于 \(0\in K\)（或从 \(K\) 中任一点开始连续取零增量趋零），有限和在 \(K\)，绝对收敛，极限亦在 \(K\)。有 \(P\nu=\nu,\ \int x\,d\nu=0,\ \nu\le M\lambda\)。

## 3. 平均部分与行差部分

写 \(\bar h=n^{-1}\sum_i h_i,\ e_i=h_i-\bar h\)。定义
\[
  U=\frac{m}{q+1}\nu+
             \sum_{j=0}^{\infty}(-q)^j P^j(\bar h-m\nu),
       \qquad V_i=\sum_{j=0}^{\infty}P^j e_i,\qquad
                      \sigma_i=U+V_i .                           \tag{5}
\]
两级数从 \(j=1\) 起绝对收敛于密度的一致范数和总变差范数，因 \(\bar h-m\nu\) 有零质量和零一次矩，\(e_i\) 有零质量，二者总变差至多 \(2m\)。故
\[
            (I+qP)U=\bar h,\qquad (I-P)V_i=e_i,\qquad\sum_i V_i=0.
\]
于是 \(\Gamma=\sum_i\Phi_i(\sigma_i)\) 的第 \(i\) 边缘为
\(\sigma_i+\sum_{j\ne i}P\sigma_j=(I+qP)U+(I-P)V_i=h_i\)。

在 (5) 拆出 \(j=0\) 项后，\(\sigma_i-h_i\) 的项分别是
\(-qm\nu/(q+1)\)、平均部分的尾和、行差部分的尾和。因此逐项求和并用 \(\sum_{j\ge1}q^{-j}=1/(q-1)\) 得
\[
                     -Lm\lambda\le\sigma_i-h_i\le Lm\lambda .
\]
实际更强的是 \(-Lm\mathcal R\le\Gamma-\sum_i\Phi_i(h_i)\le Lm\mathcal R\)。这就证明 (2) 及其上界。若 (5) 保留至 \(j=J\ge0\)，余下每个 \(\sigma_i\) 的密度误差至多
\(mM(30R^2/s^2+12R/s)q^{-J}/(q-1)\)。□

## 4. 只检验总变差误差

设目标 \(\mu_i\) 为概率，总均值为零。给定零和非负测度 \(\Pi\ge\epsilon\beta\)，并要求每个目标 \(\mu_i\ge\epsilon\beta_i\)，其中 \(\beta_i\) 是第 \(i\) 行边缘。定义
\[
          E=\sum_i(\Pi_i-\mu_i)^+(K),\qquad
          m_* = 1-\Pi(H)+E .
\]
若 \(Cm_*<\epsilon\) 就有精确耦合。证明为先保留 \(\epsilon\beta\)，对 \(\Lambda=\Pi-\epsilon\beta\) 的第 \(i\) 行取 \(r_i\in[0,1]\)，使
\[
              r_i\Lambda_i=\Lambda_i\wedge(\mu_i-\epsilon\beta_i).
\]
这里取两个测度相对于其和的密度之小者。将 \(\Lambda\) 乘 \(\prod_i r_i(x_i)\)，损失总质量至多 \(E\)，各边缘不超过余目标。放回预留即符合 (3)，且实际亏量 \(m\le m_*\)。从而最终耦合支配 \((\epsilon-Cm_*)\beta\)。若 \(\Pi\) 本身是概率，\(E\) 正是各行总变差范数误差之和的一半。

也可把所有预留 \(\epsilon\beta\) 改为 \(\epsilon\mathcal R\)，在本节判据中将 \(C\) 改为 \(L\)，由第 3 节的更强夹逼成立。修补后的下界此时只针对 \(\mathcal R\)。

**限制。** 需要显式的正预留与内含余量 \(\rho\)。普通网格常和原子本身没有这种预留。若临界体有锥尖接触，则需先处理外帽，再在内部使用本稿，不能直接令 \(\rho=0\)。
