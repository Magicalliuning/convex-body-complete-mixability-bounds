import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Constants and the two affine half-widths of the normalised pentagon. -/
noncomputable section
open Set
namespace RegularMix.P5

def t : ℝ := (Real.sqrt 5 - 1) / 2
def m : ℝ := (1+2*t)/5
def a : ℝ := (3*t-1)/5
def c : ℝ := (3+t)/5

lemma golden : t^2 + t = 1 := by
  unfold t
  linear_combination Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num) / 4

lemma t_bounds : 3/5 < t ∧ t < 2/3 := by
  have h₁ := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have h₂ := Real.sqrt_nonneg 5
  unfold t
  constructor <;> nlinarith

lemma t_pos : 0 < t := by linarith [t_bounds.1]
lemma t_lt : t < 1 := by linarith [t_bounds.2]
lemma a_pos : 0 < a := by unfold a; linarith [t_bounds.1]
lemma a_lt_t : a < t := by unfold a; linarith [t_pos]
lemma t_lt_c : t < c := by unfold c; linarith [t_bounds.2]
lemma c_lt : c < 1 := by unfold c; linarith [t_lt]
lemma c_pos : 0 < c := t_pos.trans t_lt_c
lemma m_pos : 0 < m := by unfold m; linarith [t_pos]
lemma m_lt : m < 3/5 := by unfold m; linarith [t_lt]

lemma row_sum₁ : 1+2*a = 3*m := by unfold a m; ring
lemma row_sum₂ : t+c = 3*m := by unfold c m; ring
lemma ct : c*t = m := by unfold c m; linear_combination golden / 5
lemma band_bound : (1-t)*c = 1-c := by unfold c; linear_combination -golden / 5
lemma inv_m : (1+2*t)*m = 1 := by unfold m; linear_combination 4 * golden / 5
lemma inv_t_sq : (2+t)*(1-t) = 1 := by linear_combination -golden

/-- The minimum expression makes continuity at t automatic. -/
def width (x : ℝ) : ℝ := min (t*(1+x)) ((2+t)*(1-x))

lemma width_cont : Continuous width := by unfold width; fun_prop

lemma width_left {x : ℝ} (hx : x ≤ t) : width x = t*(1+x) := by
  apply min_eq_left
  nlinarith only [golden, mul_nonneg (add_nonneg zero_le_one t_pos.le) (sub_nonneg.mpr hx)]

lemma width_right {x : ℝ} (hx : t ≤ x) : width x = (2+t)*(1-x) := by
  apply min_eq_right
  nlinarith only [golden, mul_nonneg (add_nonneg zero_le_one t_pos.le) (sub_nonneg.mpr hx)]

lemma width_nonneg {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ width x := by
  apply le_min
  · exact mul_nonneg t_pos.le (add_nonneg zero_le_one hx.1)
  · exact mul_nonneg (by linarith [t_pos]) (sub_nonneg.mpr hx.2)

lemma width_le (x : ℝ) : width x ≤ 1 := by
  rcases le_total x t with h|h
  · rw [width_left h]
    nlinarith only [golden, mul_le_mul_of_nonneg_left h t_pos.le]
  · rw [width_right h]
    nlinarith only [golden, h, mul_le_mul_of_nonneg_left h t_pos.le]

lemma width_lower {x : ℝ} (hx : 0 ≤ x) (hc : x ≤ c) : t ≤ width x := by
  apply le_min
  · nlinarith only [mul_nonneg t_pos.le hx]
  · have he : (2+t)*(1-c) = c := by unfold c; linear_combination -golden / 5
    exact t_lt_c.le.trans (he ▸ mul_le_mul_of_nonneg_left (sub_le_sub_left hc 1)
      (show 0 ≤ 2 + t by linarith [t_pos]) : c ≤ _)

end RegularMix.P5
