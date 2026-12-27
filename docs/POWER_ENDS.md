# 幂截面所需的端点余量不等式

背景为 [Wang 问题 5](https://arxiv.org/abs/1411.6190)。相关先验包括 [Shmalo 的一般线性上界](https://doi.org/10.5281/zenodo.25308811)、Boulden 关于中心对称体的[多份结果](https://doi.org/10.5281/zenodo.25053084)和[平面三份结果](https://doi.org/10.5281/zenodo.25027076)，以及 [Grunspan 的平面四边形工作](https://doi.org/10.5281/zenodo.25563853)。

这里给出一个带精确有理区间核验的实参数引理。使用它的几何论证见 POWER_STACKS.md。本文中的 \(b\) 可以是实数，应用中是截面维数。

## 1. 结论

设 \(1\le k<b,\ \alpha=k/b,\ N=b+2,\ m=1/(k+2)\)。对每个 \(1/N\le t\le m\) 取唯一 \(B\in(0,1]\) 满足
\[
       \frac{1-(1-B)^\alpha}{B}=\frac{1}{Nt}.                    \tag{1}
\]
左端随 \(B\) 从 \(\alpha\) 严增到 1，而 \(\alpha<1/(Nm)\)。所以 \(B\) 随 \(t\) 连续递减，且 \(B>2t\)。最后一点只需在 \(t=m\) 检查，此时
\((1-2m)^\alpha>1-2/N\)，因为 \(x\log(1+2/x)\) 在 \(x>0\) 严格递增。

**引理。** 以下两项之比 \(R/L\) 小于 1，
\[
 L=\int_0^{2t} x(2t-x) k(1-x)^{k-1}dx,\qquad
 R=\int_B^1 x(x-2t) k(1-x)^{k-1}dx.                              \tag{2}
\]
给出的有理上界实际小于 \(4/5\)。这比单纯知道整个幂密度能作常和耦合更强，下游需要控制每个单调成分的两个支撑端点。

## 2. 解析化简

\(L/(kt^3)=\int_0^2 s(2-s)(1-ts)^{k-1}ds\) 随 \(t\) 不增，在 \(t=m\) 等于 \(4(k/(k+2))^k\)。可用全区间内 \(x(x-2m)\) 对 \(k(1-x)^{k-1}\) 的积分为零，再用下式在 \(B=2m\) 计算。令 \(a=1-B\)，直接积分得
\[
 R=a^k\left[B(B-2t)+\frac{2(B-t)a}{k+1}
                          +\frac{2a^2}{(k+1)(k+2)}\right].
\]
\(B=1\) 时结论直接成立。否则令
\[
 \lambda=-k\log(1-B),\quad z=1/k,\quad y=1/b,\quad
 E(v)=\frac{1-e^{-v}}v,\quad F(v)=\frac{e^v-1}v,\quad
 H(v)=\frac{e^v-1-v}{v^2},\quad D(z)=\frac{\log(1+2z)}{z}
\]
各零点按连续值补齐。再令
\[
 Y=B/t=\lambda(1+2y)E(\lambda y),\qquad
 C=\frac1{\lambda F(\lambda z)}=\frac{a}{kB}.
\]
由 (1) 得 \(Y=(b+2)(1-e^{-\lambda/b})\ge(k+2)(1-e^{-\lambda/k})\)。对 \(A(r)=(r+2)(1-e^{-\lambda/r})\) 求导，\(A'(r)\) 的符号等于 \(\lambda H(\lambda/r)-2\) 的符号（消去正因子）。\(H\) 递增，故 \(A(b)\ge A(k), b>k\) 迫使
\[
                        \lambda H(\lambda z)\ge2.                \tag{3}
\]
代入 (2) 的化简，上界为
\[
 \frac RL\le \frac{e^{D(z)-\lambda}}4 (z+C)
 \left[
   Y^2(Y-2)+\frac{2CY^2(Y-1)}{1+z}
                   +\frac{2C^2Y^3}{(1+z)(1+2z)}
 \right].                                                       \tag{4}
\]
这里 \(1/(kB)=z+C,\ Y>2\)，括号内对 \(Y,C\) 都递增。

## 3. 无界尾部和有限盒核验

当 \(\lambda\ge4\)，因 \(H(v)\ge1/2\)，\(A\) 不减，\(Y=A(b)\le A(+\infty)=\lambda\)。又 \(C\le1/\lambda\)。代入 (4)，三个正项分别含 \(e^{-\lambda}\) 乘 \(\lambda^2(\lambda-2),\,\lambda(\lambda-1),\,\lambda\)，在 \([4,\infty)\) 都不增。因此只需验证
\[
 \frac{e^{D(z)-4}}4 (z+1/4)
       \left[32+\frac{24}{1+z}+\frac{8}{(1+z)(1+2z)}\right]<1.     \tag{5}
\]
按 \(z\in[0,1]\) 等分 50 段，因 \(D(z)=\int_0^2 (1+uz)^{-1}du\) 递减，分母和 \(D\) 取左端，正的 \(z+1/4\) 取右端。

若 \(\lambda\le19/10\)，则 \(\lambda H(\lambda z)\le(19/10)H(19/10)<2\)，与 (3) 矛盾。余下的 \(\lambda\) 分成 \([\ell,L_0]=[i/40,(i+1)/40],\ i=76,\ldots,159\)，仍用 \(z\) 的 50 段，记一段为 \([s,S]\)。若 \(L_0H(L_0 S)<2\) 则该盒由 (3) 排除。否则
\[
 \begin{split}
  C&\le C_+=1/(\ell F(\ell s)),\\
  Y&\le Y_+=\max_{0\le j<120}
      L_0(1+2(j+1)/120) E(L_0 j/120).
 \end{split}
\]
确实固定 \(y\) 时 \(Y\) 随 \(\lambda\) 递增，而 \(E(v)=\int_0^1 e^{-vu}du\) 递减。把 \(C,Y\) 以上界替换，并将 (4) 中首项取 \(e^{D(s)}/e^\ell\)，正因子取 \(S+C_+\)，分母处取 \(s\)。这样包含边界上所有实参数。

配套的 verify_power_ends.py 仅用 Python 标准库整数与 Fraction。以下是全部截断和舍入规则。

* \(e^v,F,H\) 分别使用 \(\sum_{j=0}^{18}v^j/(j+r)!\)，\(r=0,1,2\)。这是下界。上界再加 \(v^{19}/((19+r)!(1-v/(20+r)))\)，因为 \(0\le v\le4\)。对 \(E\) 使用 \(\sum_{j=0}^{18}(-v)^j/(j+1)!\) 作上界，由偶数阶 Taylor 余项在积分下的符号保证。
* 令 \(q=z/(1+z)\)。由反双曲正切级数，\(D(z)\) 的上界为
\[
 \frac2{1+z}\left(\sum_{j=0}^7\frac{q^{2j}}{2j+1}
                              +\frac{q^{16}}{17(1-q^2)}\right).
\]
* 每个级数上估按 \(10^{-6}\) 向上舍入，下估向下。其他四则运算保持有理数。脚本同时检查总盒数与上界 \(99/100\)。笔记本输出为
~~~text
active 2780 excluded 1420 tail 50
upper bounds rounded up 49959/62500 157577/200000 largest box (76, 48)
~~~
所以有界区间和尾部比值的严格上限均可取 \(4/5\)。这项证明用的是连续盒上的单调上下界，不依赖机器浮点精度或点采样。□
