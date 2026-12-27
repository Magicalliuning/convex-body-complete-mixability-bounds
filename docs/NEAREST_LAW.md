# 最近的零和可混合律，曲率不等式与越界质量

背景为 [Wang 问题 5](https://arxiv.org/abs/1411.6190)。相关先验包括 [Shmalo 的一般线性上界](https://doi.org/10.5281/zenodo.25308811)、Boulden 关于中心对称体的[多份结果](https://doi.org/10.5281/zenodo.25053084)和[平面三份结果](https://doi.org/10.5281/zenodo.25027076)，以及 [Grunspan 的平面四边形工作](https://doi.org/10.5281/zenodo.25563853)。

固定 \(d\ge2,\ n\ge3\)，令 \(K\subset\mathbb R^d\) 为有内点的紧凸体，重心在零，\(\mu=U(K)\)，直径为 \(D\)。记
\[
  P=\min_{X_i\sim\mu}\mathbb E|\bar X|^2,\qquad
                  \bar X=\frac1n\sum_i X_i .
\]
关注 \(n\ge d+1\)，下列必要条件也适用于较小份数。以 \(\mathcal M\) 表示在全空间中有有限二阶矩、可以 \(n\) 份同边缘且和为零的概率律。令
\[
       B_d=\int_0^1\max(t,1-t)^{-d}dt
                    =\frac{2(2^{d-1}-1)}{d-1},\qquad
       c_{d,n}=\frac{2n(n-2)}{d B_d}.
\]

**定理。** \(P=\min_{\nu\in\mathcal M} W_2^2(\mu,\nu)\)，最近律 \(\nu\) 唯一。取任一最优元组，令 \(A=\bar X,\ Y_i=X_i-A\)。则各 \(Y_i\) 的边缘均为 \(\nu\)，且它有有界紧支撑密度 \(\rho\)。有
\[
 \begin{split}
       \|\rho\|_\infty&\le |K|^{-1}\big(n/(n-1)\big)^d,\\
       -\int\rho\log\rho-\log|K| &\ \ge c_{d,n}P/D^2,\\
       \nu(\mathbb R^d\setminus K)&\ \ge
                         \frac{c_{d,n}}{d+1}\,P/D^2 .             \tag{1}
 \end{split}
\]
尤其，若能证明最近律支撑在原凸体内，即可证明可混合。一般定义下并未要求 \(\nu\) 支撑在 \(K\)。本文未证明它不越界。

## 1. 最近律

任意原联合律先作均匀重排，再减去元组平均向量，得到零和、同边缘元组，移位代价为 \(\mathbb E|\bar X|^2\)。反向给定 \(\nu\in\mathcal M\)，抽取其零和元组 \((Y_i)\)，按任一 \((Y,X)\) 耦合中 \(X\) 给定 \(Y\) 的条件律逐项补 \(X_i\)。则
\[
            P\le\mathbb E|\bar X|^2
               \le \frac1n\sum_i\mathbb E|X_i-Y_i|^2.
\]
取二次运输最优耦合即可得距离等式。若 \(\nu\) 是最近律，两处都是等号，平方范数严格凸性迫使所有 \(X_i-Y_i=\bar X\)。

由 WORST_BODY.md 第 3 节的紧凸分离与逐坐标变换，存在 Lipschitz 函数 \(\psi\) 使 \(x\mapsto|x|^2/n-\psi(x)\) 凸，且
\[
       \frac1n\sum_i\psi(x_i)\le|\bar x|^2,\qquad
                           \int \psi\,d\mu=P .                     \tag{2}
\]
那一节的构造只用固定体的紧性，无需极大性。对任一最优联合律，(2) 几乎必然取等。各行在内点且 \(\psi\) 在该点可微，故逐行求导有
\[
                  a(X_i)=\tfrac12\nabla\psi(X_i)=A.
\]
于是 \(F(x)=x-a(x)\) 在满测集上有定义，所有最优元组都给同一个边缘 \(F_\#\mu\)，且上述任一最近律也只能是它。不必预设重排。还有
\[
    \mathbb E_\mu[x\cdot a(x)]=P,\qquad
    \mathbb E_\mu[a(x)]=0,\qquad
    \mathbb E[Y\mid a(X)]=0 \quad(Y=F(X)).
                                                                    \tag{3}
\]
最后一式对各行同分布的 \((X_i,a(X_i))\) 由求和得到。

## 2. 逆映射与密度

在全空间定义
\[
  g(y)=\max_{x\in K}(\psi(x)-|x-y|^2),\qquad
  T(y)=\mathop{\rm argmax}_{x\in K}(\psi(x)-|x-y|^2).
\]
被最大化函数在 \(x\) 上为一个凹函数减 \((1-1/n)|x|^2\) 再加仿射项，因此最大点唯一。对两个最大点互代强凹不等式并相加，得
\[
       (y-z)\cdot(T(y)-T(z))\ge(1-1/n)|T(y)-T(z)|^2 .
\]
尤其 \(T\) 是 \(n/(n-1)\)-Lipschitz，且 \(\nabla g=2(T-{\rm id})\)（两向代入最大点取差商）。所以 \(g\) 为 \(C^{1,1}\)，\(DT\) 几乎处处对称且
\(0\preceq DT\preceq nI/(n-1)\)。

在 \(\psi\) 可微的内点集 \(U\) 上，由一阶条件与强凹性，\(T(F(x))=x\)。反过来若 \(T(y)=x\in U\)，必有 \(y=F(x)\)。故在 \(T^{-1}(U)\) 上 \(T\) 为到 \(U\) 的双射。由 Lipschitz 面积公式，
\[
             \rho(y)=|K|^{-1}{\bf1}_{T^{-1}(U)}(y)\det DT(y).    \tag{4}
\]
支撑紧由 \(F\) 本质有界给出，密度上界由上式给出。对 \(\nu\) 几乎所有点，\(DT\) 存在且正定。

## 3. 零和截面的二阶条件

若 \(\sum_i y_i=0\)，取各自最大点 \(x_i=T(y_i)\)，由 (2) 与 Jensen 得
\[
         \frac1n\sum_i g(y_i)\le
                 |\bar x|^2-\frac1n\sum_i|x_i-y_i|^2\le0 .
\]
在最优元组产生的 \(Y_i=X_i-A\) 上两次几乎必然等号。由 (4) 与可微性，在这些点令 \(H_i=DT(Y_i)-I\)，二阶必要条件给出
\[
      \sum_i v_i^t H_i v_i\le0\quad \text{只要}\quad\sum_i v_i=0. \tag{5}
\]
这里 \(DT\) 的可微点是 \(g\) 的二阶展开点，因为其一阶导数可微。

令 \(S=-\sum_i H_i\)。用一项 \(v\)，其余项均为 \(-v/(n-1)\)，得
\[
                    n(n-2) H_i\preceq S  \quad(\text{每个 }i).
\]
求和知 \(S\succeq0\)。此外，全部 \(H_i\) 的严格正特征值个数合计至多 \(d\)。否则将各正特征空间作外直和，其到 \(\mathbb R^d\) 的向量求和映射有非零核，违反 (5)。以矩阵下标 \(+\) 表示只保留正特征值，得
\[
           \sum_i{\rm tr}(H_i)_+
                  \le\frac{d\,{\rm tr}S}{n(n-2)}.                \tag{6}
\]
左边的记号指 \(\sum_i{\rm tr}((H_i)_+)\)。方向版也成立：对任一固定 \(v\)，若 \(b_i=v^tH_i v\)，至多一项正，且
\(\sum_i(b_i)_-\ge(n-1)^2\sum_i(b_i)_+\)。

## 4. 从位移代价得到定量曲率

写 \(J(x)=D^2\psi(x)/2\) 为 Alexandrov 几乎处处二阶导数。由半凹性 \(J\preceq I/n\)。在满测集上
\[
          DT(F(x))=(I-J(x))^{-1}.                                \tag{7}
\]
具体地，凸函数的梯度在 Alexandrov 点按其二阶展开矩阵可微（限制到可微点集）。可由二阶展开在距 \(x\) 为 \(O(r)\) 范围余项 \(o(r^2)\)，以各方向长度 \(\epsilon r\) 的左右差商夹住梯度误差，先令 \(r\to0\) 再令 \(\epsilon\to0\) 得到。用 (4) 知 \(DT\) 在 \(F(x)\) 几乎必然存在，对 \(T(F(x))=x\) 沿可微点集取导即得 (7)。故 \(J_+\) 的迹不超过 \((DT(F(x))-I)_+\) 的迹，因正特征值 \(s\) 对应 \(s/(1-s)\)。

对独立的 \(x,z\sim\mu\)，沿线段单变量求导有
\[
  (x-z)\cdot(a(x)-a(z))\le
     |x-z|^2\int_0^1{\rm tr}\big(J_+((1-t)z+tx)\big)\,dt
                                                  \quad\text{a.s.}
\]
确实，半凹函数限制到线段仍半凹，导数的奇异变差部分非正，端点在可微点，内部几乎所有点有全维二阶展开（由 Fubini，因为每个固定 \(t\) 的组合绝对连续）。所以导数增加量不超过二阶导数正部的积分。按 (3) 取期望，左边为 \(2P\)。组合点相对于 \(\mu\) 的密度至多 \(\max(t,1-t)^{-d}\)，固定较小系数的端点后换元即可。故
\[
       2P\le D^2 B_d\,\mathbb E_\mu{\rm tr}(J_+).
\]
定义 \(\gamma=\mathbb E_\nu{\rm tr}(I-DT)\)。以上不等式、(6) 和 (7) 给出
\[
                        \gamma\ge c_{d,n}\,P/D^2 .                \tag{8}
\]

## 5. 熵与越界

由 (4) 及 \(-\log t\ge1-t\)，
\[
  -\int\rho\log\rho-\log|K|=\mathbb E_\nu[-\log\det DT]\ge\gamma .
\]
熵有限由有界紧支撑密度保证。再令 \(p=\nu(K^c)\)，由在 \(K\) 内用 Hölder、在 \(\nu\) 下用特征值算术几何平均不等式得
\[
     (1-p)^{1+1/d}\le |K|^{1/d}\int\rho^{1+1/d}
            =\mathbb E_\nu[(\det DT)^{1/d}]
            \le 1-\gamma/d .
\]
左端至少为 \(1-(1+1/d)p\)。结合 (8) 得 (1)。□

**后续约束。** 非零误差不仅迫使最近律伸出原体，还要求 \(Y\) 的协方差较原律减少 \({\rm Cov}(A)\)，因为 (3) 使 \(Y,A\) 不相关。熵增加和协方差减少并不直接矛盾，均匀凸体律一般不在固定协方差的全体分布中最大化熵。
