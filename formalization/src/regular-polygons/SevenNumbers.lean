import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The heptagon in horizontal coordinates x = t*u+ t, with t = 2 cos(π/7).
Its upper boundary vertices have abscissae 0,b,c,d. The other abscissae
a,1,e,j are internal to the coupling. -/
noncomputable section
open Real Set
namespace RegularMix.Seven

def α : ℝ := π/7
def t : ℝ := 2*cos α

lemma t_loose : 17/10 < t := by
  have h : α ≤ 1/2 := by unfold α; linarith [pi_lt_d2]
  have hp : 0 ≤ α := by unfold α; positivity
  unfold t
  linarith [pow_le_pow_left₀ hp h 2, one_sub_sq_div_two_le_cos (x := α)]

lemma tp : 0 < t := by linarith [t_loose]

lemma cubic : t^3 - t^2 - 2*t + 1 = 0 := by
  have he : cos (2*(2*α)) = -cos (3*α) := by
    rw [show 2*(2*α) = π - 3*α by unfold α; ring, cos_pi_sub]
  rw [cos_two_mul, cos_two_mul, cos_three_mul] at he
  apply mul_left_cancel₀ (show t+2 ≠ 0 by linarith [tp])
  unfold t
  linear_combination 2 * he

lemma tl : 180193/100000 < t := by
  by_contra! h
  have hp : 0 < t^2 + (180193/100000 - 1)*t + ((180193:ℝ)/100000)^2 - 180193/100000 - 2 := by
    nlinarith [t_loose]
  have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hp.le
  linarith only [cubic, hn]

lemma tu : t < 180194/100000 := by
  by_contra! h
  have hp : 0 < t^2 + (180194/100000 - 1)*t + ((180194:ℝ)/100000)^2 - 180194/100000 - 2 := by
    nlinarith [t_loose]
  have hn := mul_nonneg (sub_nonneg.mpr h) hp.le
  linarith only [cubic, hn]

lemma tsq_l : (180193/100000:ℝ)^2 ≤ t^2 :=
  pow_le_pow_left₀ (by norm_num) tl.le _
lemma tsq_u : t^2 ≤ (180194/100000:ℝ)^2 :=
  pow_le_pow_left₀ tp.le tu.le _

def a : ℝ := t-1
def b : ℝ := 1+2*t-t^2
def c : ℝ := t^2+t-2
def d : ℝ := 2+t
def e : ℝ := 2+2*t-t^2
def j : ℝ := 3*t/2
def H : ℝ := t^2-1

lemma a0 : 0 < a := by unfold a; linarith [tl]
lemma a1 : a < 1 := by unfold a; linarith [tu]
lemma b1 : 1 < b := by unfold b; linarith [tl,tsq_u]
lemma be : b < e := by unfold b e; linarith
lemma ej : e < j := by unfold e j; linarith [tu,tsq_l]
lemma jc : j < c := by unfold j c; linarith [tu,tsq_l]
lemma cd : c < d := by unfold c d; linarith [tsq_u]
lemma b0 : 0 < b := zero_lt_one.trans b1
lemma bc : b < c := (be.trans ej).trans jc
lemma c0 : 0 < c := b0.trans bc
lemma d0 : 0 < d := c0.trans cd
lemma Hpos : 0 < H := by unfold H; linarith [tsq_l]

def u : ℝ := (-8 - t + 5*t^2)/7
def v : ℝ := (-4 + 3*t - t^2)/7
def r : ℝ := (-2 + 5*t + 3*t^2)/7
def q : ℝ := -1 + 2*t + 2*t^2

lemma ub : 9/10 < u ∧ u < 19/20 := by
  unfold u; constructor <;> linarith [tl,tu,tsq_l,tsq_u]
lemma vb : -3/10 < v ∧ v < 0 := by
  unfold v; constructor <;> linarith [tl,tu,tsq_l,tsq_u]
lemma rb : 19/8 < r := by unfold r; linarith [tl,tsq_l]
lemma up : 0 < u := by linarith [ub.1]
lemma rp : 0 < r := by linarith [rb]

def low (x : ℝ) := u*x + 1
def mid (x : ℝ) := v*x + (2*t-1)
def tip (x : ℝ) := (-r)*x + q
def width (x : ℝ) := min (low x) (min (mid x) (tip x))

lemma low_b : low b = H := by
  unfold low u b H
  linear_combination ((-5*t+6)/7) * cubic

lemma mid_b : mid b = H := by
  unfold mid v b H
  linear_combination ((t-4)/7) * cubic

lemma mid_c : mid c = t := by
  unfold mid v c
  linear_combination ((-t+1)/7) * cubic

lemma tip_c : tip c = t := by
  unfold tip r c q
  linear_combination ((-3*t-11)/7) * cubic

lemma tip_d : tip d = 0 := by
  unfold tip r d q
  linear_combination -3/7 * cubic

end RegularMix.Seven
end
