# 凸体均匀律的完全混合性｜交接索引

**一般命题仍未解决。** 本槽没有找到题内反例，也没有写出一般命题的证明。已落盘的结果分为 Lean 等价归约、达到精确份数的子类、连续耦合证书及反例必要条件。独立判定以同级审计队列和各项报告为准，时间线见 [PROGRESS.md](PROGRESS.md)。

## 题面与先验

[GitHub main 题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/finance-convex-body-complete-mixability.lean) 问，对任意 \(d\ge2\)、有内点紧凸体 \(K\subset\mathbb R^d\) 与整数 \(n\ge d+1\)，是否总存在各行均为 \(U(K)\) 的联合律使行向量和几乎必然恒定。若成立，和必为 \(n\) 倍体积重心。

* [原始 Lean](source/finance-convex-body-complete-mixability.lean) 的 Git blob 为 `fb61d0ccf836f8178ab660908eee1d3d68f49f6c`。其中的 `sorry` 来自上游。
* [原始提案](source/finance-convex-body-complete-mixability.json) 的 Git blob 为 `857166e84b481a00076a9aad2c26109776cceb99`。
* 背景为 [Wang 问题 5](https://arxiv.org/abs/1411.6190)。相关先验包括 [Shmalo 的一般线性上界](https://doi.org/10.5281/zenodo.25308811)、Boulden 关于中心对称体的[多份结果](https://doi.org/10.5281/zenodo.25053084)和[平面三份结果](https://doi.org/10.5281/zenodo.25027076)，以及 [Grunspan 的平面四边形工作](https://doi.org/10.5281/zenodo.25563853)。 关于 Beta 律另见 [Grunspan](https://doi.org/10.5281/zenodo.25603870)。本槽按 [先验提醒](PRIOR_ART_NOTICE.md) 记录为 MONITOR，不作首创或全题关闭声明。

## 三个优先入口

1. [IntegerWitness.lean](IntegerWitness.lean) 的 `counterexample_iff_integer_test`。如果原题为假，则某个满维有理有限点凸包在 \(n=d+1\) 有**一份有限整数表**可以排除常和耦合，反之亦然。精确词判定 `rejectWords` 已写成 Lean 可计算布尔函数。标签集、体积和矩在 Lean 中是数学定义。[几何说明](INTEGER_BAND.md) 和 [Python 实现](integer_band.py) 分离了这段计算。没有顶点数、维数或网格精细度的全局上界。
2. [对偶等号归约](DUAL_RIGIDITY.md) 将固定维临界份数的全称问题等价到已经可混合、边界实解析且正曲率的凸体上。待证的是每个零均值、有界且在平衡截面满足和非负的函数都几乎处处线性。[含尖点的稳定性](CAP_RIGIDITY.md) 给出 \(L^1\) 版本与邻域扰动的等价。这里没有无条件消去非线性等号函数。
3. [任意高度比的中心对称底双锥](DOUBLE_CONE_ALL.md)、[严格带权底等高双锥](EQUAL_BIPYRAMID_ALL.md)、[锥高比 2∶1 的二维底](ASYMMETRIC_BIPYRAMID_21.md) 是可直接复核的锐份数子类。最后一种含三角形底，四份和五份分别用 20、34 个有理原子，其余份数用 [隐高度](HIDDEN_HEIGHT.md)。

## Lean 4 的覆盖范围

目录根部 15 份源码都沿用上游命名空间和归一化测度。表中顺序允许串行编译。独立编译、核检查与公理检查范围见每个送审单。

| 文件 | 主要结果 |
|---|---|
| [CriticalLift](CriticalLift.lean) | `critical_iff_all` 以圆柱升维证明全维度临界命题等价于全命题。没有把单个固定维度的任意份数化为该维的一次临界检验。 |
| [EmpiricalCoupling](EmpiricalCoupling.lean) | 平均边缘等价、拼接、有限份数窗口、对偶接触。 |
| [OrthogonalArrays](OrthogonalArrays.lean) 与 [Ellipsoid](Ellipsoid.lean) | 显式和为零的正交变换族，`ellipsoid_threshold` 覆盖任意维椭球的题面份数。 |
| [CompactMoments](CompactMoments.lean)、[ScalarDual](ScalarDual.lean)、[Quadrature](Quadrature.lean) | 紧支撑分离、固定和及 `body_quadrature_iff`。对每个连续实函数可单独挑 \(n\) 个点，同时精确命中重心和该函数积分。 |
| [BoxApprox](BoxApprox.lean)、[GridWitness](GridWitness.lean) | 有限支撑整数表一致逼近与精确平衡元组的分离。 |
| [IncreasingLimit](IncreasingLimit.lean)、[RationalPolytopes](RationalPolytopes.lean) | 递增内逼近保持极限混合性。`rat_critical_iff_all` 允许只查所有维数的有理凸包临界情形。 |
| [FiniteBands](FiniteBands.lean)、[IntegerWitness](IntegerWitness.lean) | 成本网格与定位网格可不同，有限标签加逐坐标容差给出完整否证归约。 |
| [SimplexOrbit](SimplexOrbit.lean)、[SimplexSharp](SimplexSharp.lean) | 顶点循环置换给单纯形临界构造。`simplex_sharp` 证明最小正份数为 \(d+1\)。单纯形所有更大份数另有 [带权解析证明](WEIGHTED_SIMPLEX.md)。 |

## 连续实例与搜索边界

| 证据 | 实际含义 |
|---|---|
| [GRID](GRID.md)、[数据](grid_probe.json) | 8 个非对称多边形的 24 个有限网格松弛有有理可行解。只排除对应网格的分离。 |
| [BARYCENTRIC_TEST](BARYCENTRIC_TEST.md)、[数据](bary_cells.json) | 维数 3 至 7 的 12 个有理算例与平面对照，加入逐胞元一次矩。有限可行仍不能推出连续混合。 |
| [整数表测试](test_integer_band.py) | 二维两份、三维三份标准单纯形可以分离，均在题目范围之外。同表在临界份数分离失败。 |
| [连续三角剖分](TRIANGLE_CERT.md)、[第二个五边形](PENTAGONS.md)、[刚性](TRIANGLE_RIGIDITY.md)、[邻域](PENTAGON_NEIGHBORHOODS.md) | 两个非对称五边形在三、四、五份各有显式连续耦合。原子数为 88、70、70 与 2564、53、54。公共重心坐标、配平和有向边抵消保证完整边缘，秩和连通检验给出所有 \(n\ge3\) 的共同邻域。首例四、五份用纵向放大三倍的仿射像。 |
| [不等高样条证明](ASYMMETRIC_BIPYRAMID_21.md) | [四份](asym_signed_4_4.json) 核 0 至 26 阶、[五份](asym_4_5.json) 核 0 至 47 阶。有限阶足够来自分段多项式的变号上界。切半单纯形的严格性和中央开片须一并核验。 |

五边形生成器在挑候选边时有浮点启发式。最终证书和独立核验使用整数或有理数。重建记录见 [PENTAGON_REBUILD.txt](PENTAGON_REBUILD.txt)。搜索失败、超时或某个特殊密度出现负值均不构成否证。

## 解析证明按用途选读

* **单纯形、截面和投影。** [所有一维投影](POWER_CONCAVE.md) 都能在题面阈值混合，各方向可能需要不同耦合。[带权单纯形](WEIGHTED_SIMPLEX.md) 的精确权条件为 \((d+1)\max_i w_i\le\sum_i w_i\)。[递归截面与直积](RECURSIVE_BODIES.md)、[幂轮廓](POWER_STACKS.md)、[径向轮廓](RADIAL_JOIN.md) 和 [非线性截面中心](ORBIT_FIBERS.md) 延伸了构造。单调与多峰情形另见 [平面单调半宽](MONOTONE_PLANE.md)、[多半径](MULTIRADIUS.md)、[不同峰位](MIXED_PEAKS.md)。
* **凸直和与双锥。** [Beta 两组分配](BETA_GROUPS.md) 处理所有整数参数 \(p,r\ge2\)，含两个不同大小的组，支撑 [中心对称因子与带权因子的凸直和](FREE_SUM_ALL.md)。当两因子都不对称，[隐高度](HIDDEN_HEIGHT.md) 式 (3) 给权条件，第二因子的带权参数不超过其维数且第一因子参数不超过其维数加一时可达题面阈值。等高双锥的底体仍须满足严格带权假设。任意非对称底与任意高度比的组合仍有缺口。
* **开邻域。** [椭球](STABILITY.md)、[单纯形](SIMPLEX_NEIGHBORHOOD.md)、[中心对称平面体](SYMMETRIC_PLANE_NEIGHBORHOOD.md)、[单调轮廓](PROFILE_NEIGHBORHOOD.md) 允许不保留对称性的扰动。[圆盘](DISK_1001.md) 给出重心零且 \(B\subset K\subset1.001B\) 的显式界。[区间正核](INTERVAL_KERNELS.md) 及 [平行多面体](CUBE_TV.md) 给出显式总变差常数。
* **稳定性与有效证明。** [截面密度](AC_COUPLING.md) 把刚性等价到整张平衡截面都有正下界的绝对连续耦合，临界锥顶有弱可积端点。[总变差](TV_STABILITY.md) 另需负缩像严格内含。[多边缘](JOINT_STABILITY.md) 和 [面片条件](JOINT_FACETS.md) 说明不同支撑的限制。[显式修补](EXPLICIT_REPAIR.md)、[正向网格](POSITIVE_GRID.md)、[极点边界](EXTREME_BOUNDARY.md) 和 [球交](BALL_INTERSECTIONS.md) 给出附带条件的有限证书路线。
* **反例的限制。** [最坏凸体](WORST_BODY.md) 与 [逐法向条件](NORMAL_FIBERS.md) 迫使正误差极大体有非极点开边界片。[最近律](NEAREST_LAW.md) 给出越界质量下界。[正则原像](RESIDUAL_FIBERS.md) 对均值律绝对连续部分给出惯性和原像数约束，[逐方向交点界](RESIDUAL_CROSSINGS.md) 也适用于奇异均值律。[平衡二分](BALANCED_BISECTION.md) 只把剩余支撑维数总和压至 \(d\)。[最小二乘的负值](LEAST_SQUARES.md) 只否定一种特殊构造。
* **退化二次型的极值。** [极大投影](EXTREMAL_PROJECTION.md) 给出同时控制各个方向的矩阵界，并限制同一投影律所有可行截面的重心。[图上线段](PROJECTION_SEGMENTS.md) 进一步说明，若极大化二次型秩小于维数，投影的凹轮廓图必须有至少 \(1-1/n\) 的边缘质量落在非平凡线段上。两个结论都以正极大误差存在为假设。

## 笔记本复算

下列片段仅供指定笔记本 WSL2 槽位，在该槽目录串行执行。Mac 上仅作文本、SSH 调度、回收及规定的送审操作。以下是复算说明，本轮依台北时间 07:15 交接通知提前收口，07:30 后不启动长计算。运行前须满足当次授权与时限。不要对已验收的结果文件重新运行写入型生成器。Python 检验器仅用标准库，使用正常解释器，禁用优化启动。

~~~bash
set -euo pipefail
cd .
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1
export LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 TMPDIR="$PWD"
exec 8>./.slotlock
nice -n 19 flock -n 8 || exit 11
job() {
    local key value unit
    while read -r key value unit; do
        if [[ "$key" = "MemAvailable:" ]]; then
            [[ "$value" -ge 12582912 ]] || return 12
            nice -n 19 "$@"
            return $?
        fi
    done </proc/meminfo
    return 12
}
for p in verify_exact_rational.py verify_grid.py verify_bary.py test_integer_band.py \
    verify_triangle_rigidity.py verify_scaled.py verify_interval_kernels.py \
    verify_cube_tv_v2.py verify_power_ends.py verify_double_cone_large.py \
    verify_double_ramps.py verify_join_large.py verify_join_ramps.py \
    verify_bipyramid_tail.py verify_heights.py test_asym.py; do
    printf '==== %s ====\n' "$p"
    job python3 -B -u "$p"
done
printf '==== finished 16 sequential checks ====\n'
~~~

16 组顺序回放的原始输出见 [REPLAY_16.txt](REPLAY_16.txt)。其中 `test_asym.py` 固定两份有符号高度证书，显式检查循环首原子与变异输入。`verify_asym.py` 单独使用时必须传文件名。`verify_triangle_rigidity.py` 与 `verify_scaled.py` 分别覆盖四份和两份五边形证书。双锥积分数据有 1082 组，凸直和积分数据有 3472 组，详见 [截断矩](TRUNCATED_MOMENTS.md) 和 [Beta 分组](BETA_GROUPS.md)。

在同一带锁会话内，以下为 Lean 4.33.1 的依赖顺序。共享工具链与 mathlib 只读。输出写入新建的本槽回放目录，避免复用旧模块。

~~~bash
W="${OMA_MATH_ROOT:-/path/to/oma-math}"
export PATH="$W/toolchain/bin:$PATH"
out=$(job mktemp -d "$PWD/replay.XXXXXXXX")
export LEAN_PATH="$out:$W/mathlib/.lake/build/lib/lean"
for lib in "$W"/mathlib/.lake/packages/*/.lake/build/lib/lean; do
    if [[ -d "$lib" ]]; then export LEAN_PATH="$LEAN_PATH:$lib"; fi
done
for name in CriticalLift EmpiricalCoupling OrthogonalArrays Ellipsoid \
    CompactMoments ScalarDual Quadrature BoxApprox GridWitness \
    IncreasingLimit RationalPolytopes FiniteBands IntegerWitness \
    SimplexOrbit SimplexSharp; do
    job lean -j1 -DautoImplicit=false -DwarningAsError=true \
        -o "$out/$name.olean" "$name.lean"
done
~~~

这里不编译上游占位题面，也不把脚本执行成功当成独立审签。若要寻找反例，下一步应构造能让 `integer_band.py` 在题内返回严格分离的有理几何与整数表。若走正向路线，关键仍是对任意正则可混合体证明对偶等号刚性。
