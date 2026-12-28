import ScalarMean
import SquareDensity

/- The first two partners are reflected about their common centre.  Relative
to a unit interval before the change of variable, a tent weight flattens
the positive part of the affine residual after the change of variable. -/
noncomputable section
open MeasureTheory Set CentralInterval SquareFan
namespace ParaShell

def width (p : ℝ) := 1 - |p|
def pos (p r u : ℝ) := -p + r*u
def loc (p : ℝ) := pos p (width p)
def ell (p s : ℝ) := 1 - 3*p*s
def tent (p u : ℝ) := 1 + 3*|p| * (width p)^2*(1/2-|u|)

variable {p u : ℝ}

lemma width_pos (hp : |p| ≤ 11/20) : 0 < width p := by
  unfold width
  linarith

lemma pos_mem {r : ℝ} (hr : 0 ≤ r) (h : |p| + r ≤ 1) (hu : u ∈ J) : pos p r u ∈ J := by
  have hb := abs_le.mp (show |p| ≤ 1-r by linarith)
  unfold pos
  constructor
  · linarith [mul_le_mul_of_nonneg_left hu.1 hr]
  · linarith [mul_le_mul_of_nonneg_left hu.2 hr]

lemma loc_mem (hp : |p| ≤ 11/20) (hu : u ∈ J) : loc p u ∈ J :=
  pos_mem (width_pos hp).le (by unfold width; linarith) hu

lemma tent_lower (hu : u ∈ J) (hp : |p| ≤ 11/20) : 3/4 ≤ tent p u := by
  have ht := abs_nonneg p
  have h : |p| * (1-|p|)^2 ≤ 4/27 := by
    linarith only [SquareBudget.gap (u := 3/4*(1-|p|)) (by linarith)]
  unfold tent width
  linarith only [h, mul_nonneg (mul_nonneg ht (sq_nonneg (1-|p|)))
      (sub_nonneg.mpr (abs_le.mpr hu))]

lemma tent_pos (hp : |p| ≤ 11/20) (hu : u ∈ J) : 0 ≤ tent p u :=
  (by norm_num : (0:ℝ) ≤ 3/4).trans (tent_lower hu hp)

lemma tent_cap (hp : |p| ≤ 11/20) (u : ℝ) : tent p u ≤ width p * (13/5) := by
  have ht := abs_nonneg p
  have he : |p| * (1-|p|) ≤ 1/4 := by nlinarith [sq_nonneg (2*|p|-1)]
  unfold tent width
  linarith only [hp, mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ 1-|p|),
    mul_nonneg (mul_nonneg ht (sq_nonneg (1-|p|))) (abs_nonneg u)]

private lemma tent_cubic {t : ℝ} (ht : t ≤ 11/20) :
    1 + 3*t*(1-t)^2*(1/2) ≤ (1-t)*(1 + 3*t^2 + 7/10) := by
  have hq : 0 ≤ 9/2*t^2-141/40*t+(9/2*(11/20)^2-6*(11/20)+16/5) := by
    linarith only [sq_nonneg (t-47/120)]
  linarith only [ht, mul_nonneg (sub_nonneg.mpr ht) hq]

lemma tent_top (hp : |p| ≤ 11/20) (u : ℝ) :
    tent p u ≤ width p * (ell p (loc p u) + 7/10) := by
  have hm : p*u ≤ |p| * |u| := by rw [← abs_mul]; exact le_abs_self _
  have he : (1-|p|)*|p|^2 = (1-|p|)*p^2 := by rw [sq_abs]
  unfold tent ell loc pos width
  linarith only [tent_cubic hp,he,mul_le_mul_of_nonneg_left hm (sq_nonneg (1-|p|))]

lemma tent_bot (hp : |p| ≤ 11/20) (hu : u ∈ J) :
    width p * (ell p (loc p u) - 6/5) ≤ tent p u := by
  have hb : -(p * loc p u) ≤ |p| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (loc_mem hp hu))
  have he : |p| * (1-|p|) ≤ 1/4 := by nlinarith [sq_nonneg (2*|p|-1)]
  have hw := width_pos hp
  have hb' := mul_le_mul_of_nonneg_left hb hw.le
  have ht := tent_lower hu hp
  unfold ell width at *
  linarith only [ht,hb',he,hw]

lemma ell_pos (hp : |p| ≤ 11/20) (hu : u ∈ J) : -13/20 ≤ ell p u := by
  have ht : |p*u| ≤ 11/20 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hu)).trans hp
  unfold ell
  linarith [(abs_le.mp ht).2]

lemma ell_out (hp : |p| ≤ 11/20)
    (he : (u ≤ -p - width p ∧ -1 < -p - width p) ∨
          (-p + width p ≤ u ∧ -p + width p < 1)) : ell p u ≤ 6/5 := by
  unfold ell
  rcases le_total 0 p with h|h
  · unfold width at he
    rw [abs_of_nonneg h] at he hp
    rcases he with h₁ | h₂
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left h₂.1 h,
        mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 2*p+1/10 by linarith)]
  · unfold width at he
    rw [abs_of_nonpos h] at he hp
    rcases he with h₁ | h₂
    · nlinarith [mul_le_mul_of_nonpos_left h₁.1 h,
        mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ -2*p+1/10 by linarith)]
    · linarith

end ParaShell
