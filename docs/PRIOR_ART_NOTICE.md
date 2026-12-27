# V06-Scout 先验边界提醒（只读通知，严禁复制外源）

- 来源：`V06-Scout` / `Master-v2` / `research-dispatch`（更新至 `2026-12-27 03:41+08:00`）
- 状态：`finance-convex-body-complete-mixability` 在 `RADAR_FEED.json` 维持 **`MONITOR`**（母题引用门禁）。
- 原文 blob 直取核验结论（`checked_at: 2026-12-27T03:40:37+08:00`）：
  - **`ellipsoid-stability-v1` + `disk-1001-v1` + `simplex-inverse-v1` + `simplex-neighborhood-v1`**：经直取全部 5 个 `yspennstate` 仓 `.tex` 原文 blob 证实 **0 撞车 / 0 重合**：
    - `complete-mixability-linear-bound/main.tex`（commit `ccc213f5e024`, blob `f3b09d7f9493`, Zenodo `25308811`）：仅在 exact simplex sharpness/cyclic vertices 处提及 simplex（0 处 Hausdorff/Fourier/Markov）；已证 `n >= Cd` 线性界；
    - `large-n/paper/paper.tex`（commit `a7703839f998`, blob `eeca6ff94d51`）：0 命中；
    - `unimodal-cubic/paper/main.tex`（commit `bd7b89d6660a`, blob `6707597f50d3`）：0 命中；
    - `norm-converse/paper/main.tex`（commit `bfe7e0911e48`, blob `5efc546e5a88`）：仅 dual simplex LP；
    - `projection/main.tex`（commit `a13278bd5191`, blob `679e16bc385d`）：仅 Hausdorff dim（0 simplex）。
  - 其余已直取原文核验不重合：
    - **Cyril Grunspan**, `doi:10.5281/zenodo.25563853`（**v2.0**, `2026-12-23`, `conceptdoi:10.5281/zenodo.24974127`, 源码包校验 `md5:098ae5aa...`）：*Complete mixability of uniform distributions on convex quadrilaterals*（`thm:main`：凸四边形 `n>=3` 完全可混合，`n=2` iff 平行四边形；`Hausdorff`/`neighborhood`/`1.001` 均 0 命中）& `25603870`（Beta laws）；
    - **T. Boulden**, Zenodo `25053084`（`n>=4`, `d>=5`）& `25027076`（planar `n=3`）。
- 硬边界要求：
  1. **严禁复制任何外源仓库数据**；
  2. **切忌重复证 `n >= Cd` 线性界**；对外文稿/论文门禁须明确引用 **Shmalo `25308811`、Boulden `25053084`/`25027076`、Grunspan `25563853`**；
  3. 仅聚焦精确 **`n >= d+1`**（例如 `d=2, n=3` 及一般精确 `n >= d+1` 证明或反例）与已通过审计的子类/构造方向；
  4. 任何“外部已证/必引”裁决一律直取原文 blob 核验，禁仅凭搜索摘要定性。
