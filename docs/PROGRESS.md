# finance_mixability｜工作记录

**交接入口**　[成果索引](RESULTS.md) · [本轮交接汇总](#本轮交接汇总) · [独立队列快照](#独立队列快照) · [核验输出](REPLAY_16.txt)

一般命题仍开。15 份自写 Lean 均已获独立 PASS。最直接的形式化入口是 [IntegerWitness.lean](IntegerWitness.lean)，连续子类实例见 [五边形](PENTAGON_NEIGHBORHOODS.md) 与 [不等高双锥](ASYMMETRIC_BIPYRAMID_21.md)。

## 台北时间记录

- 台北时间 02:49 开始。只使用指定笔记本 WSL2 目录执行计算，单进程锁、nice 19、单线程，启动前检查可用内存及磁盘。Mac 只作文本、调度、回收和指定送审命令。
- 02:50 从 lefttosolve2/open-math-agents 的 main 取得题面，WSL2 核对 Git blob。Lean 为 fb61d0ccf836f8178ab660908eee1d3d68f49f6c，提案为 857166e84b481a00076a9aad2c26109776cceb99。source/ 中的 sorry 是上游题面占位。
- 02:53 先处理半圆盘三份情形。用高端薄层配对保留单调余密度。一般凸体命题待解。
- 截止安排为台北时间 07:30 停开长计算，07:50 前交接退出。只向 Audit-Gatekeeper 提交，不作独立审签。
- 02:53 回传 HALF_DISK.md，已入队 finance_mixability-half-disk-v1（paper-gate）。证明候选覆盖半圆盘及其仿射像的全 n≥3，引用 Wang–Wang 单调密度定理。独立审查待定。
- 02:54 回传 half_disk_cert.json 与 verify_exact_rational.py，已入队 finance_mixability-half-disk-bounds-v1。WSL2 标准库 Fraction 试算给出余斜率下界 1/24、余三角裕量 1/250，10 个变异样本被拒。此项只核常数，独立复核留给审计端。
- 02:58 回传 GRID.md、grid_probe.json 及三个脚本，入队 finance_mixability-polygrid-v1。8 个凸多边形的 24 个有限松弛均有有理可行权重，只排除相应网格的反例。
- 03:01 回传 atom_p0.json、TRIANGLE_CERT.md、verify_atoms.py，入队 finance_mixability-pentagon-continuous-v1。五边形面积 12，三坐标和 (9,14)，用 88 个共享重心坐标的原子及有向边抵消证明连续边缘。等待独立复验。
- 03:03 只读审计队列显示 half-disk-v1、half-disk-bounds-v1 已由 Audit-Gatekeeper 标 PASS（v05-probcomb），仅限子类证明和标量证书。其余当时仍在审核。
- 03:04 收到 PRIOR_ART_NOTICE.md。V06-Scout 将目标调整为 MONITOR。Y. Shmalo 的线性界 n≥Cd 见 https://doi.org/10.5281/zenodo.25308811 。本槽只攻精确阈值和明确子类，不复做线性界，不复制其他仓库数据。
- 03:06 队列显示 pentagon-continuous-v1 与 polygrid-v1 均 PASS。审计方另作扫描线、抽点检查及篡改试验。第二个多边形的探索 LP 达到步数上限，不能判作反例。WSL2 可用共享只读 Lean 4.33.1 编译环境。
- 03:10 提交 MONOTONE_SECTIONS.md，入队 finance_mixability-monotone-sections-v1。指定单调同心截面类在 d≥3 达到题面阈值，d=2 仅得 n≥4。
- 03:12 回传 CriticalLift.lean，入队 finance_mixability-critical-lift-v1。证明全维数临界命题与上游全命题等价。笔记本 Lean 4.33.1 -j1 -DautoImplicit=false -DwarningAsError=true 复编退出码 0，#print axioms 列出 propext、Classical.choice、Quot.sound。独立审计待定。
- 03:14 另一五边形的 n=4,5 证书 tri_big0_n4.json、tri_big0_n5.json 已送审 finance_mixability-pentagon-n45-v1，分别 53、54 个原子。正在求同一多边形的三份证书。
- 03:19 MONOTONE_PLANE.md 已入队 finance_mixability-monotone-plane-v1。构造推广至任意连续单调凹半宽 g，覆盖全 n≥3。以极限三角等式定伙伴区间，用均值对称区间混合修复余密度。一般非单调或非直中线的问题仍开。
- 03:22 STABILITY.md 已入队 finance_mixability-ellipsoid-stability-v1。对任意固定 d≥2，在椭球的某个邻域内允许非对称扰动，覆盖全 n≥3；给出一般的正密度稳定性判据。
- 03:25 DISK_1001.md 已入队 finance_mixability-disk-1001-v1。无对称的显式平面邻域 B⊆K⊆1.001B（重心归零），使用 S³ 投影与球面转移算子证明全 n≥3。等待独立审阅。
- 03:26 独立报告给出 monotone-plane-v1、monotone-sections-v1、pentagon-n45-v1 的 PASS。已记录文献与文档补充建议，保留送审原件不改。
- 03:30 LOCAL_PATCH.md 已入队 finance_mixability-local-patch-v1。只在内部有限个开邻域上需要正密度，以相交链控制正交补。
- 03:31 PROFILE_NEIGHBORHOOD.md 入队 finance_mixability-profile-neighborhood-v1。单调半宽平面族（线性尖三角形除外）允许任意小非对称边界扰动，覆盖 n≥3。
- 03:34–03:35 分别提交 SIMPLEX_INVERSE.md 与 SIMPLEX_NEIGHBORHOOD.md，队列 finance_mixability-simplex-inverse-v1、finance_mixability-simplex-neighborhood-v1。任意固定 d≥2，单纯形的某邻域内覆盖全 n≥d+1。利用酉标架、边缘右逆、帽区扇形协方差和截断修正。待独立审查，半径非显式。
- 03:37 只读审计队列显示 ellipsoid-stability-v1、disk-1001-v1、local-patch-v1、profile-neighborhood-v1 均 PASS。
- 03:41 提交 DUAL_RIGIDITY.md，入队 finance_mixability-dual-rigidity-v1。将一般命题等价归约到已可混合实解析凸体上的有界等号函数刚性，尚未证明刚性。
- 03:42 单纯形右逆、邻域定理双项独立 PASS。第二个五边形的 n=3 连续证书 tri_big0_n3.json（2564 个原子）已回传，配合已有 4、5 证书覆盖该多边形全部 n≥3，入队 finance_mixability-pentagon-all-n-v1。另附 PENTAGONS.md。笔记本 -O 试跑三件均拒 7 项变异。
- 03:46 DUAL_RIGIDITY.md、五边形全份数组合获独立 PASS。新提交 SYMMETRIC_PLANE_NEIGHBORHOOD.md，入队 finance_mixability-symmetric-plane-neighborhood-v1。以两边界一点内部圆锥测度耦合和缩半反号证明中心对称平面凸体邻域的等号刚性。引用更新后的 V06 四项先验。
- 03:51 提交 CAP_RIGIDITY.md，入队 finance_mixability-cap-rigidity-v1。证明尖顶在反射缩放下接触边界时，仍可从不稳定性提取 L¹ 等号函数。包括相对密度扰动。
- 03:54 中心对称平面凸体邻域独立 PASS。正在补充平均边缘、耦合拼接和对偶等号的 Lean 引理。
- 03:55 CAP_RIGIDITY.md 获独立 PASS。PRODUCT_RIGIDITY.md 入队 finance_mixability-product-rigidity-v1。即使两耦合奇异，直积刚性也与各因子刚性等价。
- 03:55 回传 EmpiricalCoupling.lean，入队 finance_mixability-empirical-coupling-v1。以 CriticalLift 为依赖，笔记本严格 Lean 编译退出码 0，三处 #print axioms 只列 propext、Classical.choice、Quot.sound。两份 Lean 的独立编译结果仍以审计队列为准。
- 03:56 MULTIRADIUS.md 入队 finance_mixability-multiradius-v1。允许区间、欧氏球、复赋范球各自按不同单调凹函数缩放，给出全 n≥d+1 及跨所有剖面的统一邻域候选。
- 03:59 只读队列已确认 PRODUCT_RIGIDITY.md 与 MULTIRADIUS.md 两项独立 PASS。转向一般体的最小方差耦合与形状极值。
- 04:02 WORST_BODY.md 送审 finance_mixability-worst-body-v1。若存在反例，仿射归一化的最小均方误差极大体存在，须有不含极点的相对开边界片。还得到极点元组间隔和全部扇形凸函数测试不等式。一般非极点边界片尚未排除。
- 04:04 generators/ 六个纯标准库生成脚本入队 finance_mixability-cert-generators-v1。三份短证书从零重建与原 JSON 数据一致；最大证书的重建在同一单进程槽内运行。
- 04:07 POWER_CONCAVE.md 入队 finance_mixability-power-concave-v1。证明候选覆盖任意实 k≥1 的凹函数幂密度及每个 n≥k+2，推出本题所有一维投影均可在精确阈值混合。仍需同一个向量耦合，未作首创性判断。
- 04:08 WORST_BODY.md 已由独立审查标记 PASS。该极值性质不排除非光滑极大体。
- 04:11 MIXED_PEAKS.md 已入队 finance_mixability-mixed-peaks-v1。允许先增后减和不同峰位，逐组半径比阈值 1/d 保证所有 n≥d+1。菱形给出条件均匀截面法的局限，本身仍可混合。
- 04:12 审计方已给 POWER_CONCAVE.md 独立 PASS，故 WORST_BODY.md 中任何正极值都必须有 rank M≥2。生成器复核亦 PASS，短件逐字节相同，较长三份证书的生成过程仍由笔记本重建。
- 04:14 NEAREST_LAW.md 入队 finance_mixability-nearest-law-v1。由最优元组同步减均值得唯一最近零和可混合律，证明候选给出增熵和越界质量的定量下界，尚需排除越界。
- 04:16 MIXED_PEAKS.md 已获独立 PASS。
- 04:17 NORMAL_FIBERS.md 入队 finance_mixability-normal-fibers-v1。用随法向变化的凸支撑约束得逐面零质量、零一次矩及凸序，平面边长五次方系数 1/180。
- 04:20 NEAREST_LAW.md 独立 PASS。最近律必须定量越界的必要条件已通过，未排除越界。
- 04:21 BALANCED_BISECTION.md 送审 finance_mixability-balanced-bisection-v1。n≥d+1 个等体积凸体能逐行超平面平分体积，两个子节点重心和不变。最大位移递归后各行极限支撑维数之和≤d，仍需消除非零残余。
- 04:23 NORMAL_FIBERS.md 获独立 PASS。计划用二维三旋转、三维五个正交变换和分块拼接在 Lean 中直接覆盖任意维椭球的题面阈值。
- 04:24 BALANCED_BISECTION.md 独立 PASS。最大证书在笔记本重建到第 5 次 Gram 消元，尚在继续。
- 04:27 AC_COUPLING.md 送审 finance_mixability-ac-coupling-v1。刚性等价于整个零和截面上有正下界的绝对连续耦合，尖锥顶候选最优密度端点为弱 L^(1+d/(d−1))。其中包括单纯形。
- 04:28 CAP_VOLUME.md 入队 finance_mixability-cap-volume-v1。归一化扇形协方差行列式≤t 的区域可由有界个半径 O_d(t) 的球覆盖，体积阶 t^d 最优。
- 04:29 JOINT_STABILITY.md 入队 finance_mixability-joint-stability-v1。推广至各行不同密度及不同均值。无接触时允许独立扰动各体，临界接触时须保留共同的重心零支撑。
- 04:31 最大证书自 04:04 起重建完成。PENTAGON_REBUILD.txt 已入队 finance_mixability-pentagon-rebuild-v1，笔记本 cmp 和 SHA-256 确认四份原件和重建件均逐字节相同。生成器候选 triangulation 的随机翻边有一处浮点阈值，几何、消元及独立核验仍全为整数/有理数。
- 04:31 AC_COUPLING.md、CAP_VOLUME.md 获独立 PASS，临界锥顶密度强端点排除和统一弱端点成立。开始单进程 Lean 正交变换与椭球证明编译。
- 04:33 CriticalLift.lean 独立 PASS。审计报告标注复编、leanchecker RC=0、KernelAudit 17/0，题面 Git blob 比对一致，只有三项标准公理。该文件是全维数临界阈值归约。
- 04:34 JOINT_STABILITY.md 已获独立 PASS。允许各边缘与均值不同，临界尖顶处的共同体要求保留。
- 04:37 WEIGHTED_SIMPLEX.md 送审 finance_mixability-weighted-simplex-v1。给出不等权单纯形精确条件与严格权下的分变量 L¹ 等号刚性。Lean 正交族首编已核对空间五矩阵代数，正修复二维加法与风格检查。
- 04:38 五边形复现记录的独立审查 PASS。已核对王、王 2016 Joint Mixability 作者稿定理 3.2 的单调不同边缘条件。
- 04:40 RECURSIVE_BODIES.md 送审 finance_mixability-recursive-bodies-v1。把投影结果推广至 (d+1)max w≤Σw 的所有正权，并得直积、反复仿射缩放的截面体（含锥、棱台、连接）的加权刚性与全份数邻域。
- 04:41 WEIGHTED_SIMPLEX.md 由独立核验方标记 PASS。04:40:50 零和正交族 OrthogonalArrays.lean 已入队 finance_mixability-orthogonal-arrays-v1。
- 04:43 EmpiricalCoupling.lean 独立 PASS。Ellipsoid.lean 在笔记本严格编译成功，#print axioms 只列三项标准公理，连同两项依赖已送审 finance_mixability-ellipsoid-lean-v1。开始处理紧支撑近似耦合到精确耦合的形式化。
- 04:46 RECURSIVE_BODIES.md 独立 PASS。有限矩分离的 Lean 证明先用任意有限族约束的像分离目标向量，再用紧性取交。现有 24 组有限网格仅作必要条件探测。
- 04:49 CompactMoments.lean 严格编译退出码 0，通过三项标准公理检查，已回传送审 finance_mixability-compact-moments-v1。EmpiricalCoupling.olean 由同一源重新得到，下一步连接到原题常和截面。
- 04:50 OrthogonalArrays.lean 独立 PASS。核验报告含严格复编和 leanchecker，无额外公理。
- 04:51 ScalarDual.lean 送审 finance_mixability-scalar-dual-v1。已在 WSL2 严格编译，mix_iff_scalar 只依赖三项标准公理。原始向量耦合等价于先固定和向量，再对任意单个有界连续测试函数选择满足均值上界的一个元组。
- 04:54 Quadrature.lean 笔记本严格编译成功，已送审 finance_mixability-quadrature-v1。body_quadrature_iff 使用 main 原定义，把存在联合律双向等价为对每个连续实函数作 n 点等权求积，同时命中重心及函数积分。一般存在性待证。
- 04:55 BARYCENTRIC_TEST.md 已入队 finance_mixability-barycentric-test-v1。逐胞元仿射判据对所有维数给出完备反例枚举和单次可行的弱二阶误差。继续做三至五维整数探测。
- 04:57 bary_cells.json 和 bary_probe.py 已入队 finance_mixability-bary-probe-v1。三至七维 12 个非对称凸包及二维正对照在 n=d+1 的一阶矩松弛中可行，n=2 三角形负对照被拒。
- 04:57 Ellipsoid.lean 及 CompactMoments.lean 已获独立 PASS。核验器 verify_bary.py 入队 finance_mixability-bary-verify-v1，不调用求解器，笔记本试跑核对 14 组档案并拒绝 95 个篡改件。
- 05:02 ScalarDual.lean、Quadrature.lean、BARYCENTRIC_TEST.md、bary-probe 和 bary-verify 的独立报告均为 PASS。
- 05:03 verify_power_ends.py 入队 finance_mixability-power-end-bounds-v1。对 4200 个连续参数盒排除 1420，余 2780 及 50 个尾部区间用有理界核对，最大比值上界分别为 49959/62500、157577/200000。正在将区间不等式用于不同幂次的截面体。
- 05:03 POWER_ENDS.md 入队 finance_mixability-power-ends-v1。给出上述区间核验的完整解析化简、端点和无穷尾部处理。
- 05:04 POWER_STACKS.md 已入队 finance_mixability-power-stacks-v1。允许不同非对称组按 (1−x)^α_j 缩放且总幂≥1，得锐权下常和及分变量刚性。核心为右端点按二次矩逐级回收，保证每个条件成分的收缩比例。
- 05:08 power-end-bounds、power-ends 及 power-stacks 的独立报告均为 PASS。新增方向为在 Lean 中验证固定网格整数势函数反例判据的双向完备性。
- 05:11 BoxApprox.lean 严格首编成功，三项标准公理，入队 finance_mixability-box-approx-v1。任意紧集连续实函数都可由间距 1/k 的有限支撑整数表除以 k 一致逼近。
- 05:13 GridWitness.lean 严格编译成功并回传，入队 finance_mixability-grid-witness-v1。finite_grid_witness 在主问题原始定义下给出某张有限支撑整数网格表可严格分离的充要条件。无固定网格上限。
- 05:14 JOINT_FACETS.md 送审 finance_mixability-joint-facets-v1。临界接触的共同面片允许各行独立改变，所得弱密度指数随帽体积变化。不同体的严格支撑条件仍不足，文末给出所有 d≥2 的显式负对照，不是原题反例。
- 05:18 JOINT_FACETS.md 已获独立 PASS。另找到任意单调凹径向截面的双边分位比较，正将其接入不等权向量构造。
- 05:19 RADIAL_JOIN.md 送审 finance_mixability-radial-join-v1。任意单调凹径向轮廓、椭球或复赋范球径向组、非对称加权底。用同一 Beta 分位数双边控制两组尺度，含幂和、凸直和与跨全部轮廓的统一邻域。
- 05:22 DOUBLE_CONE.md 已入队 finance_mixability-double-cone-v1。任意中心对称平面底、任意偏高甚至单侧双锥，三维 n≥4 全份数成立并有一致非对称邻域。奇数份由二次密度拆成两组不同凹密度。
- 05:25 GROUPED_SUM.md 入队 finance_mixability-grouped-sum-v1。整数小参数 Beta 的带权混合及开片性质、分组凸直和、任意维中心对称底偏高双锥的阈值偶数份，及有限旋转对称的非对称例子。
- 05:30 WSL2 的浮点正则方程试探发现圆盘、方形在三份平坦最小平方解中心取负。LEAST_SQUARES.md 给出与采样无关的连续解析严格界，已入队 finance_mixability-least-squares-v1。按协方差、规范改变幂权能改变符号，但无单一已测参数覆盖所试形状，未当成精确证据。
- 05:31 RADIAL_JOIN.md、DOUBLE_CONE.md、GROUPED_SUM.md 的独立报告均为 PASS。
- 05:33 EXPLICIT_REPAIR.md 已回传并送审 finance_mixability-explicit-repair-v1。负缩像有正余量时，逐行残差按几何级数显式修补，允许奇异亏量和超额剪裁，给出误差阈值与尾界。LEAST_SQUARES.md 已获独立 PASS。
- 05:35 POSITIVE_GRID.md 已入队 finance_mixability-positive-grid-v1。整数格点列用相同尺寸的均匀立方体耦合实现，截面体积上下和给出有限有理式，覆盖严格夹逼的一整族凸体。严格负缩内含下，对刚性可混合体充要。
- 05:37 EXPLICIT_REPAIR.md 已获独立 PASS。EXTREME_BOUNDARY.md 送审 finance_mixability-extreme-boundary-v1。边界卷积在内部支配体积的零集意义；面积几乎处处是极点的凸体有局部判据，无需边界光滑。
- 05:38 POSITIVE_GRID.md 独立 PASS。BALL_INTERSECTIONS.md 已送审 finance_mixability-ball-intersections-v1。固定公共内球、半径、维数与份数后，有理交替枚举返回全部球交的精确开覆盖，或在给定距离内给出整数反例证书。未给全尺度上界。
- 05:40 BoxApprox.lean、GridWitness.lean 及 EXTREME_BOUNDARY.md 均获独立 PASS。现有九份自写 Lean 文件均已通过独立复核。
- 05:43 BALL_INTERSECTIONS.md 已获独立 PASS。verify_interval_kernels.py 在 WSL2 零浮点逐段有理积分后已回传并送审 finance_mixability-interval-integrals-v1。
- 05:44 INTERVAL_KERNELS.md 送审 finance_mixability-interval-kernels-v1。得到三、四、五份显式多项式核，正下界为 1/12、7/90、4/143。高维奇数份双锥的半径分组仍在研究，未用试算作证明。
- 05:46 TV_STABILITY.md 已入队 finance_mixability-tv-stability-v1。总变差开性等价于严格内含和截面正预留，允许原子及孔洞。接触情况下全支撑一致边缘的小总变差扰动也可失效。
- 05:47 verify_cube_tv.py 和 CUBE_TV.md 分别送审 finance_mixability-cube-tv-bounds-v1、finance_mixability-cube-tv-v1。对任意维度给出保守有理半径，支持不同边缘并覆盖全部 n≥3。
- 05:49 独立复核指出 interval-integrals 第一版裸 assert 可被 -O 跳过，group-d 已原位改成显式异常、禁优化启动并重新送审。笔记本和回传目录均可见修正版。INTERVAL_KERNELS.md 解析部分获独立 PASS。另给立方体常数的核验器加相同防护并逐格校验正文 25 个分母，25 个变异均被拒绝。回传 verify_cube_tv_v2.py 送审 finance_mixability-cube-tv-bounds-v2，保留已入审的第一版。
- 05:54 四维临界五份 DOUBLE_CONE_4D.md 送审 finance_mixability-double-cone-4d-v1。任意中心对称三维底，Beta(2,3) 拆为反射对和正多项式三行核。
- 05:58 TV_STABILITY、区间积分修正版、立方体常数及证明均获独立 PASS（group-d 也已原位修复首版两项优化保护）。TWO_ROUNDINGS.md 送审 finance_mixability-two-roundings-v1，给出相邻计数和相邻区间的标量充分条件。
- 05:59 verify_double_cone_large.py 入队 finance_mixability-double-cone-large-bounds-v1。WSL2 有理覆盖 64 个参数区间，截断矩上界严格低于 −1/1000。
- 06:00 DOUBLE_CONE_LARGE.md 已送审 finance_mixability-double-cone-large-v1。任意 p≥64 维中心对称底，偏高双锥全部 n≥p+2。核心是尾部整组回收后用两段密度下界配平。
- 06:01 double_ramps.json 及 generate_double_ramps.py 送审 finance_mixability-ramp-brackets-v1。1082 对低中维参数的两矩解有整数包络，(3,2) 走独立多项式核。
- 06:03 TRUNCATED_MOMENTS.md 及 verify_double_ramps.py 已分别入队 finance_mixability-truncated-moments-v1、finance_mixability-ramp-cap-check-v1。2164 个组，1103 个非空积分区间，严格有理覆盖 2110 个叶区间。大维常数、双取整引理和四维五份均已获独立 PASS。
- 06:04 DOUBLE_CONE_ALL.md 送审 finance_mixability-double-cone-all-v1。双锥的任意维中心对称底、任意高度比和全部锐份数已形成一条含计算证书的证明。全题仍开。
- 06:08 DOUBLE_CONE_LARGE、TRUNCATED_MOMENTS 及 double_ramps 的根和全部截断积分均获独立 PASS。扩展至凸直和的 3472 组根包络生成器与数据已送审 finance_mixability-join-brackets-v1。
- 06:10 DOUBLE_CONE_ALL.md 全维定理获独立 PASS。进一步发现 Beta 乘积可直接将第二参数 ≥4 的问题降至双锥参数 2，仅参数 3 需单独处理。
- 06:11 verify_join_ramps.py 与 verify_join_large.py 已回传送审 finance_mixability-join-cap-check-v1、finance_mixability-join-large-bounds-v1。3472 组，13888 个有向分支，需积分的 3045 个分支由 3586 个子区间覆盖。
- 06:13 BETA_GROUPS.md 和 FREE_SUM_ALL.md 分别入队 finance_mixability-beta-groups-v1、finance_mixability-free-sum-all-v1。达成任意整数参数 ≥2 的两组 Beta 等和分配；任意中心对称体 A 与严格带权可混合体 B 的凸直和达到精确阈值。B 不要求以交点为重心，可退至边界。
- 06:18 IncreasingLimit.lean 已回传并送审 finance_mixability-increasing-limit-v1。归一化体积的向量和标量积分随递增内逼近收敛，再由等权求积和紧性把混合性传到极限。
- 06:19 只读队列新报 PASS 包括 join-brackets、join-cap-check、join-large-bounds、beta-groups 和 free-sum-all。凸直和证明及其用到的分组参数已获独立复核。
- 06:20 RationalPolytopes.lean 已回传并入队 finance_mixability-rational-polytopes-v1。rat_critical_iff_all 给出全题与有理有限点凸包的临界份数全称命题等价；固定 d,n 可只查包含于 K 的有理凸包。没有假设从一开始就满维。
- 06:21 收到 QUOTA_WRAPUP_NOTICE.md，按更早的 07:15 前做交接。FiniteBands.lean 已回传并入队 finance_mixability-finite-bands-v1。对所有紧支撑概率，把每个检验条件放松到有限标签和逐坐标带宽，跨全部尺度仍与原命题等价。
- 06:24 IntegerWitness.lean 回传并入队 finance_mixability-integer-witness-v1。counterexample_iff_integer_test 左侧逐字对应上游 main 的否定。组合部分 rejectWords 为可计算布尔检查。几何标签与积分仍用数学定义，没有在 Lean 内实现多面体剖分。
- 06:28 verify_triangle_rigidity.py 已回传送审 finance_mixability-tri-rigidity-check-v1。四个连续证书经分布 Hessian 的有限秩、连通图及单行替换检验得到 140、598、54、56 个核心三角形。首例伙伴区其余列的相对总密度上界为 4243578096945/7395555347677，其余三项为零。
- 06:29 TRIANGLE_RIGIDITY.md 已入队 finance_mixability-tri-rigidity-v1。用仿射原子上的一阶变分及 Hessian 对称方程传递斜率，开相交或单列替换传递截距，最后仅需覆盖反射伙伴区。面积 28 的五边形覆盖所有 n≥3 的共同非对称邻域。
- 06:30 首例纵向扩大三倍，面积变为 36，重心为 (3,14)。四份、五份各 70 原子，分别 65、69 个秩三节点，全部 72 块都有同截距。回传 tri_scaled_n4.json、tri_scaled_n5.json、search_scaled.py、verify_scaled.py 和 PENTAGON_NEIGHBORHOODS.md，分别送审 scaled-pentagon-n4、scaled-pentagon-n5、scaled-check、pentagon-neighborhoods 的 v1。两例均有全份数邻域候选。
- 06:32 ORBIT_FIBERS.md 已送审 finance_mixability-orbit-fibers-v1。用等径向边缘、联合满秩的小增量把轨道等号提升到开片，允许截面形状和中心非线性变化。显式例子以 v Re(z²) 为竖向单纯形中心，全部 n≥max(3,q+1) 成立。
- 06:34 只读队列已显示 tri-rigidity-check、tri-rigidity、scaled-pentagon-n4、scaled-pentagon-n5、scaled-check 和 pentagon-neighborhoods 六项全部 PASS。两个非对称五边形的全临界窗口和邻域结论已独立复核。
- 06:37 ORBIT_FIBERS 已获独立 PASS。SimplexOrbit.lean 以循环置换给出任意维满维单纯形 d+1 份混合，严格编译后已回传送审 finance_mixability-simplex-orbit-v1。
- 06:38 回传 integer_band.py 与 test_integer_band.py，入队 finance_mixability-band-geometry-v1。精确计算任意维有理凸包的有限标签、半开边界、体积与矩，动态规划检查所有词。二维两份、三维三份两个题外负对照可分离，临界份数同一表不可分离。
- 06:39 INTEGER_BAND.md 送审 finance_mixability-band-interface-v1。SimplexSharp.lean 已回传并入队 finance_mixability-simplex-sharp-v1，形式化满维单纯形最小正可混份数恰为 d+1。IsLeast 只说最小值，任意更大份数的单纯形结论另有解析证明。
- 06:44 推进到非中心对称底、两锥同高的情形。verify_bipyramid_tail.py 已回传送审 finance_mixability-bipyramid-tail-v1。覆盖 N=6 至 31 的全部临界窗口，481 组含 247 个奇数，最小斜率裕量 6203/222264。
- 06:48 BIPYRAMID_NONSYMMETRIC.md 已入队 bipyramid-nonsymmetric-v1。进一步回传 height4_4.json、height4_5.json、height5_5.json，生成脚本 knots.py、seek5.py 和 verify_heights.py，分别入队 height-spline-four、height-spline-five、height-moments 的 v1。关键三维底五份得到 11 个有理原子，独立于样条生成式的偶矩检查已交。
- 06:49 EQUAL_BIPYRAMID_ALL.md 已入队 finance_mixability-equal-bipyramid-all-v1。高于临界的有限窗口用有向路径与 Dirichlet 坐标，临界用高端配平和低维偶矩证书，得到任意底维、重心等高双锥的全部份数及邻域候选。底体须有严格带权混合，邻域另须其分变量刚性。b≥4 的稿件和 481 个参数、低维第一组已获独立 PASS。
- 06:53 低维高度样条及偶矩核验全部获独立 PASS。HIDDEN_HEIGHT.md 已送审 finance_mixability-hidden-height-v1。通过先取隐高度、再重抽实际截面，允许两因子都不对称。在第二因子的带权参数不超过本维数时，包括若干单纯形的直积，达成临界阈值及邻域。
- 06:56 高度比 2∶1，底维 2，五份找到 34 个有理原子。asym_4_5.json、asym_knots.py 与 verify_asym.py 已回传，分别送审 asym-45-v1、asym-verify-v1。48 阶数的原始矩与半单纯形条件另行核验，四份的首轮小库未得解。
- 06:57 等高双锥全维稿 equal-bipyramid-all-v1 已由独立队列判 PASS。不等高四份的一个中间解被半片严格性否决，未用作证书。
- 06:58 重新逐半片过滤，得到锥高比 2∶1 的四份 20 原子精确证书。asym_signed_4_4.json 和 asym3.py 已入队 asym-44-v1，验证阶数为 0 至 26。五份为 0 至 47。
- 06:59 已回传 ASYMMETRIC_BIPYRAMID_21.md、test_asym.py，分别入队 asym-bipyramid-21-v1、asym-cases-v1。对二维底有严格带权混合性的 2∶1 双锥覆盖全 n≥4，分变量刚性时有共同邻域，例为三角形底。另核固定首原子、26 个变异与平片负对照。
- 07:03 四份不等高证书 asym-44-v1 已获独立 PASS。新增 RESIDUAL_FIBERS.md，送审 residual-fibers-v1。给出正则原像上各逆 Hessian 求和与正惯性指数的守恒式，平面三份有正定点时要求至少十个不同原像。该限制只用于最优残差均值律的绝对连续部分。
- 07:04 独立队列显示 increasing-limit、rational-polytopes、finite-bands、integer-witness、simplex-orbit、hidden-height 的 v1 均 PASS。整数反例条件主链已复核。RESIDUAL_CROSSINGS.md 回传送审 residual-crossings-v1，所得逐方向交点界允许残差向量律奇异，正误差排除纯原子残差。
- 07:06 酉标架与不等高双锥的计算、解析边界已列入 RESULTS.md。asym-bipyramid-21-v1、asym-cases-v1 及 residual-fibers-v1 已获独立 PASS。07:05 开始按交接顺序串行回放 16 组 Python 检验，首 12 组已结束，含双锥 1082 组精确积分。
- 07:08 EXTREMAL_PROJECTION.md 已入队 extremal-projection-v1。极大化误差时存在同一个耦合控制每个方向，同一投影律全部可行的凸体截面重心都受正交条件约束。
- 07:09 residual-crossings-v1 已由独立审计标 PASS。16 组核验串行回放全部完成，退出码 0。回传原始输出 REPLAY_16.txt 并入队 replay-16-v1，含凸直和 3472 组、3586 个积分叶区间，未运行新生成器。
- 07:09 PROJECTION_SEGMENTS.md 入队 projection-segments-v1。正最坏误差若由秩低于维数的二次型取得，凹轮廓至少 1−1/n 投影质量必须通过非平凡仿射段。全秩和分片仿射的情形仍未排除。
- 07:10 RESULTS.md 已写好并入队 handoff-index-v1。索引包含 15 份 Lean 依赖顺序、标量投影与向量问题的区别、反例有限证书入口、双锥及五边形子类条件、16 组核验的复算命令。
- 07:11 仅在 WSL2 对照 Mac 回传文本。15 份自写 Lean、1 份上游 Lean、原有 36 份 Python（含 generators/）以及 17 份 JSON（含上游提案）均逐字节一致。63 份成果 Markdown 与两份记录正文无缺漏，部分新增的 WSL 镜像仅多末尾换行。79 处本地成果引用均存在。重新核对 main 两个 Git blob 一致。
- 07:12 projection-segments-v1、replay-16-v1 已获独立 PASS。针对回放审查中旧版 JSON 读取的非阻塞备注，增加 verify_frozen_inputs.py，先行检查 16 份固定数据的摘要、重复键、布尔位置及非整数值，28 个负对照均被拒。已回传并入队 frozen-inputs-v1，未改任何已通过审计的原件。仅做完整性预检，仍需运行相应的数学核验器。

## 本轮交接汇总

**结论为部分攻克，未解全称命题。** 没有发现题面范围内的反例。完整入口见 [RESULTS.md](RESULTS.md)，顺序回放见 [REPLAY_16.txt](REPLAY_16.txt)。本轮只送审，未改上游题面或将一般命题冒充为已证。

1. [IntegerWitness.lean](IntegerWitness.lean) 在原定义下给出否定命题的双向等价。若有反例，则某维满维有理有限凸包在临界份数有一份有限整数带宽证书。Lean 已形式化词判定，几何与积分提取另见 [INTEGER_BAND.md](INTEGER_BAND.md)。没有有效的统一规模上界。
2. 椭球和单纯形临界构造、任意一维投影、单纯形及中心对称平面体的非对称邻域、若干递归截面体、凸直和与双锥达到相应阈值。双锥请区分中心对称底任意高度、严格带权底等高、严格带权二维底高比 2∶1。非对称五边形仅证明给定两例及邻域。子类不能覆盖全部凸体。
3. 完成 8 个多边形的 24 个网格松弛、维数 3 至 7 的 12 个一次矩探测以及正负对照。只在题外较小份数获得分离。连续五边形与样条证书另经解析论证从有限数据恢复全部边缘。
4. [DUAL_RIGIDITY.md](DUAL_RIGIDITY.md) 所需的一般正则体等号刚性仍未证明。极大误差、投影轮廓和最优残差的新限制尚未排除有平直边界片的极大体、全秩极值及奇异均值律。后续重点是处理这些缺口，或实际构造一份题内严格分离表。
5. 按台北时间 07:15 前交接的通知收口。无新的长计算或常驻进程，独立审签以 Audit-Gatekeeper 的后续记录为准。

### 独立队列快照

- 07:13 台北时间，本槽 109 个唯一送审编号，106 个 PASS、3 个 AUDITING。simplex-sharp-v1 已获 PASS，因此 15 份自写 Lean 均已有独立复核。未结为 extremal-projection-v1、handoff-index-v1、frozen-inputs-v1。通过数包含核验器与交接记录，不能当作独立定理数。
- 07:13:51 更新，extremal-projection-v1 获独立 PASS。本槽 109 项中 107 项 PASS，尚在 AUDITING 的只有 handoff-index-v1（成果索引）和 frozen-inputs-v1（附加输入预检）。15 份 Lean、上述解析稿及原有精确证书均已有独立报告。
