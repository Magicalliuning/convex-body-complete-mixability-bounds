import SkewBody
import BivariateData

/- A polynomial parametrization of the two independent cuts. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Skew
open Normalize Bi Data Twin

def side (x y : ℝ) := val x y [[3,15,18,6],[12,33,18],[15,18],[6]]
def cutP (x y : ℝ) := val x y [[0,3,12,6],[3,21,18],[9,18],[6]]
def cutQ (x y : ℝ) := val x y [[0,3,12,6],[0,9,12],[0,6]]
def site0 (_x _y : ℝ) := O
def site1 (x y : ℝ) := B (side x y)
def site2 (x y : ℝ) := C (side x y) (cutP x y)
def site3 (x y : ℝ) := D (side x y) (cutQ x y)
def site4 (x y : ℝ) := E₀ (side x y)
def site5 (x y : ℝ) := xy (val x y [[1,6,6],[8,18,6],[13,12],[6]]) (val x y [[1,9,18,6],[4,27,18],[9,18],[6]])
def site6 (x y : ℝ) := xy (val x y [[1,9,18,6],[8,27,18],[13,18],[6]]) (val x y [[1,6,6],[1,6]])
def body (x y : ℝ) := beveled (side x y) (cutP x y) (cutQ x y)
def common (x y : ℝ) := site1 x y + site3 x y + site5 x y + site0 x y

lemma factors (x y : ℝ) :
    cutP x y * (1+x+y) = (x+y) * side x y ∧ cutQ x y * (1+x+y) = y * side x y := by
  constructor <;> norm_num [cutP,cutQ,side,val,atR] <;> ring

lemma equal_sums (x y : ℝ) :
    site2 x y + site4 x y + site6 x y + site0 x y = common x y := by
  ext j
  fin_cases j <;>
    norm_num [common,site0,site1,site2,site3,site4,site5,site6,O,B,C,D,E₀,xy,
      cutP,cutQ,side,val,atR,PiLp.add_apply] <;> ring

lemma dimensions {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Size (side x y) (cutP x y) (cutQ x y) := by
  refine ⟨Bi.pos _ (by decide +kernel) hx hy,Bi.pos _ (by decide +kernel) hx hy,?_,?_⟩
  · apply sub_pos.mp
    unfold side cutP
    rw [sub_eq_add_neg,← minus_apply,← plus_apply]
    exact Bi.pos _ (by decide +kernel) hx hy
  apply sub_pos.mp
  unfold side cutQ
  rw [sub_eq_add_neg,← minus_apply,← plus_apply]
  exact Bi.pos _ (by decide +kernel) hx hy

lemma mem5 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : site5 x y ∈ body x y := by
  apply (dimensions hx hy).mem
  · change 0 ≤ val x y [[1,6,6],[8,18,6],[13,12],[6]]
    exact Bi.nonneg _ (by decide +kernel) hx.le hy.le
  · change 0 ≤ val x y [[1,9,18,6],[4,27,18],[9,18],[6]]
    exact Bi.nonneg _ (by decide +kernel) hx.le hy.le
  · change val x y [[1,6,6],[8,18,6],[13,12],[6]] ≤ val x y [[3,15,18,6],[12,33,18],[15,18],[6]]
    exact Bi.le _ _ (by decide +kernel) hx.le hy.le
  · change val x y [[1,9,18,6],[4,27,18],[9,18],[6]] ≤ val x y [[3,15,18,6],[12,33,18],[15,18],[6]]
    exact Bi.le _ _ (by decide +kernel) hx.le hy.le
  have h := Bi.nonneg [[3,21,60,108,108,36],[15,72,156,216,108],[27,81,132,108],[21,30,36],[6]] (by decide +kernel) hx.le hy.le
  refine h.trans (le_of_eq ?_)
  norm_num [site5,side,cutP,cutQ,xy,val,atR]
  ring

lemma mem6 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : site6 x y ∈ body x y := by
  apply (dimensions hx hy).mem
  · change 0 ≤ val x y [[1,9,18,6],[8,27,18],[13,18],[6]]
    exact Bi.nonneg _ (by decide +kernel) hx.le hy.le
  · change 0 ≤ val x y [[1,6,6],[1,6]]
    exact Bi.nonneg _ (by decide +kernel) hx.le hy.le
  · change val x y [[1,9,18,6],[8,27,18],[13,18],[6]] ≤ val x y [[3,15,18,6],[12,33,18],[15,18],[6]]
    exact Bi.le _ _ (by decide +kernel) hx.le hy.le
  · change val x y [[1,6,6],[1,6]] ≤ val x y [[3,15,18,6],[12,33,18],[15,18],[6]]
    exact Bi.le _ _ (by decide +kernel) hx.le hy.le
  have h := Bi.nonneg [[3,21,60,108,108,36],[24,153,408,540,288,36],[90,495,996,792,180],[192,795,1008,360],[231,612,360],[144,180],[36]] (by decide +kernel) hx.le hy.le
  refine h.trans (le_of_eq ?_)
  norm_num [site6,side,cutP,cutQ,xy,val,atR]
  ring

set_option maxHeartbeats 800000 in
lemma area0 (x y : ℝ) : det (site0 x y) (site1 x y) (site2 x y) = val x y d0 := by
  norm_num [site0,site1,site2,det,d0,val,atR,O,B,C,side,cutP,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area2 (x y : ℝ) : det (site0 x y) (site1 x y) (site6 x y) = val x y d2 := by
  norm_num [site0,site1,site6,det,d2,val,atR,O,B,side,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area3 (x y : ℝ) : det (site3 x y) (site5 x y) (site2 x y) = val x y d3 := by
  norm_num [site2,site3,site5,det,d3,val,atR,C,D,side,cutP,cutQ,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area4 (x y : ℝ) : det (site3 x y) (site5 x y) (site4 x y) = -val x y d4 := by
  norm_num [site3,site4,site5,det,d4,val,atR,D,E₀,side,cutQ,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area6 (x y : ℝ) : det (site0 x y) (site3 x y) (site4 x y) = val x y d6 := by
  norm_num [site0,site3,site4,det,d6,val,atR,O,D,E₀,side,cutQ,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area7 (x y : ℝ) : det (site0 x y) (site3 x y) (site6 x y) = -val x y d7 := by
  norm_num [site0,site3,site6,det,d7,val,atR,O,D,side,cutQ,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area8 (x y : ℝ) : det (site5 x y) (site1 x y) (site0 x y) = -val x y d8 := by
  norm_num [site0,site1,site5,det,d8,val,atR,O,B,side,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area9 (x y : ℝ) : det (site5 x y) (site1 x y) (site2 x y) = val x y d9 := by
  norm_num [site1,site2,site5,det,d9,val,atR,B,C,side,cutP,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area16 (x y : ℝ) : det (site0 x y) (site2 x y) (site1 x y) = -val x y d16 := by
  norm_num [site0,site1,site2,det,d16,val,atR,O,B,C,side,cutP,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area18 (x y : ℝ) : det (site0 x y) (site2 x y) (site5 x y) = val x y d18 := by
  norm_num [site0,site2,site5,det,d18,val,atR,O,C,side,cutP,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area19 (x y : ℝ) : det (site4 x y) (site6 x y) (site0 x y) = -val x y d19 := by
  norm_num [site0,site4,site6,det,d19,val,atR,O,E₀,side,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area20 (x y : ℝ) : det (site4 x y) (site6 x y) (site3 x y) = val x y d20 := by
  norm_num [site3,site4,site6,det,d20,val,atR,D,E₀,side,cutQ,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area21 (x y : ℝ) : det (site0 x y) (site4 x y) (site1 x y) = -val x y d21 := by
  norm_num [site0,site1,site4,det,d21,val,atR,O,B,E₀,side,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area22 (x y : ℝ) : det (site0 x y) (site4 x y) (site3 x y) = -val x y d22 := by
  norm_num [site0,site3,site4,det,d22,val,atR,O,D,E₀,side,cutQ,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area23 (x y : ℝ) : det (site0 x y) (site4 x y) (site5 x y) = -val x y d23 := by
  norm_num [site0,site4,site5,det,d23,val,atR,O,E₀,side,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area24 (x y : ℝ) : det (site6 x y) (site2 x y) (site1 x y) = -val x y d24 := by
  norm_num [site1,site2,site6,det,d24,val,atR,B,C,side,cutP,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area25 (x y : ℝ) : det (site6 x y) (site2 x y) (site3 x y) = val x y d25 := by
  norm_num [site2,site3,site6,det,d25,val,atR,C,D,side,cutP,cutQ,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area26 (x y : ℝ) : det (site0 x y) (site6 x y) (site1 x y) = -val x y d26 := by
  norm_num [site0,site1,site6,det,d26,val,atR,O,B,side,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area27 (x y : ℝ) : det (site0 x y) (site6 x y) (site3 x y) = val x y d27 := by
  norm_num [site0,site3,site6,det,d27,val,atR,O,D,side,cutQ,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area28 (x y : ℝ) : det (site2 x y) (site4 x y) (site0 x y) = val x y d28 := by
  norm_num [site0,site2,site4,det,d28,val,atR,O,C,E₀,side,cutP,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area29 (x y : ℝ) : det (site2 x y) (site4 x y) (site1 x y) = val x y d29 := by
  norm_num [site1,site2,site4,det,d29,val,atR,B,C,E₀,side,cutP,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area30 (x y : ℝ) : det (site2 x y) (site4 x y) (site3 x y) = -val x y d30 := by
  norm_num [site2,site3,site4,det,d30,val,atR,C,D,E₀,side,cutP,cutQ,xy]
  ring

set_option maxHeartbeats 800000 in
lemma area31 (x y : ℝ) : det (site2 x y) (site4 x y) (site5 x y) = val x y d31 := by
  norm_num [site2,site4,site5,det,d31,val,atR,C,E₀,side,cutP,xy]
  ring

end PentMix.Table.Param.Skew
