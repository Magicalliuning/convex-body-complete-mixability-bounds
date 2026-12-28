import SevenWidth
import Slice

/-! The seven genuine supporting half-planes in the affine chart.
For x = t (X+1), y = t Y / (2 sin(π/7)), the left side is x=0. -/
noncomputable section
open Set Real MeasureTheory
namespace RegularMix.Seven

def L := 1/t
def V := 2*sin α / t
lemma Lpos : 0 < L := div_pos one_pos tp
lemma Vpos : 0 < V := by
  have h : 0 < sin α := sin_pos_of_pos_of_lt_pi (by unfold α; positivity)
    (by unfold α; linarith [pi_pos])
  exact div_pos (by positivity) tp
lemma Lt : L*t = 1 := one_div_mul_cancel tp.ne'

lemma trigsq : 4*sin α ^ 2 = 4-t^2 := by
  unfold t
  linear_combination 4 * sin_sq_add_cos_sq α

lemma trig2 : 2*cos (π-2*α) = 2-t^2 ∧ 4*sin α*sin (π-2*α) = 1+2*t-t^2 := by
  rw [cos_pi_sub, sin_pi_sub, cos_two_mul, sin_two_mul]
  constructor
  · unfold t; ring
  · rw [show 4 * sin α * (2 * sin α * cos α) = (4*sin α ^ 2)*t by unfold t; ring, trigsq]
    linear_combination -cubic

lemma trig3 : 2*cos (3*α) = t^2-t-1 ∧ 4*sin α*sin (3*α) = -3-t+2*t^2 := by
  rw [cos_three_mul, sin_three_mul]
  constructor
  · have h := cubic; unfold t at *; linear_combination h
  · rw [show 4 * sin α * (3 * sin α - 4 * sin α ^ 3) =
      (4*sin α ^ 2)*(3-4*sin α ^ 2) by ring, trigsq]
    linear_combination (-t-1) * cubic

private lemma line_eq (x y δ X Y m z : ℝ) (hc : 2*cos δ = X)
    (hs : 4*sin α*sin δ = Y) (hp : 0 < Y)
    (hm : X+Y*m=0) (hz : Y*z=(X+2)*t) :
    (L*x-1)*cos δ + V*y*sin δ ≤ 1 ↔ y ≤ m*x+z := by
  have ht : 0 < 2*t := by linarith [tp]
  have h : ((L*x-1)*cos δ + V*y*sin δ - 1) * (2*t) = (y - (m*x+z))*Y := by
    have hd : ((L*x-1)*cos δ + V*y*sin δ - 1) * (2*t) =
        (x-t)*(2*cos δ) + y*(4*sin α*sin δ) - 2*t := by
      unfold L V
      have hne := tp.ne'
      field_simp
      ring
    rw [hd, hc, hs]
    linear_combination x * hm + hz
  have sc {p q : ℝ} (hq : 0 < q) : p*q ≤ 0 ↔ p ≤ 0 := by
    constructor
    · intro hx; exact nonpos_of_mul_nonpos_left hx hq
    · intro hx; exact mul_nonpos_of_nonpos_of_nonneg hx hq.le
  rw [← sub_nonpos, ← sc ht, h, sc hp, sub_nonpos]

lemma low_side (x y : ℝ) :
    (L*x-1)*cos (π-2*α) + V*y*sin (π-2*α) ≤ 1 ↔ y ≤ low x := by
  apply line_eq x y _ _ _ u 1 trig2.1 trig2.2 b0
  · unfold u
    linear_combination ((-5*t+6)/7)*cubic
  · linear_combination cubic

lemma mid_side (x y : ℝ) :
    (L*x-1)*cos (3*α) + V*y*sin (3*α) ≤ 1 ↔ y ≤ mid x := by
  apply line_eq x y _ _ _ v (2*t-1) trig3.1 trig3.2
  · linarith [tu,tsq_l]
  · unfold v
    linear_combination ((-2*t+5)/7)*cubic
  · linear_combination 3*cubic

lemma tip_side (x y : ℝ) :
    (L*x-1)*cos α + V*y*sin α ≤ 1 ↔ y ≤ tip x := by
  apply line_eq x y _ t (4-t^2) (-r) q rfl (by linarith [trigsq])
  · linarith [tsq_u]
  · unfold r
    linear_combination ((3*t+8)/7)*cubic
  · unfold q
    linear_combination (-2*t-4)*cubic

private def side (x y : ℝ) (i : Fin 7) :=
  (L*x-1)*cos (angle 7 π i) + V*y*sin (angle 7 π i) ≤ 1

private lemma side0 (x y : ℝ) : side x y 0 ↔ 0 ≤ x := by
  unfold side angle
  norm_num
  constructor
  · intro h
    apply nonneg_of_mul_nonneg_right _ Lpos
    linarith
  · intro h; linarith [mul_nonneg Lpos.le h]

private lemma side1 (x y : ℝ) : side x y 1 ↔ -y ≤ low x := by
  rw [side, show angle 7 π 1 = 2*π-(π-2*α) by unfold α angle; norm_num; ring,
    cos_two_pi_sub, sin_two_pi_sub, ← low_side x (-y)]
  simp only [mul_neg,neg_mul]

private lemma side2 (x y : ℝ) : side x y 2 ↔ -y ≤ mid x := by
  rw [side, show angle 7 π 2 = 2*π-3*α by unfold α angle; norm_num; ring,
    cos_two_pi_sub, sin_two_pi_sub, ← mid_side x (-y)]
  simp only [mul_neg,neg_mul]

private lemma side3 (x y : ℝ) : side x y 3 ↔ -y ≤ tip x := by
  rw [side, show angle 7 π 3 = 2*π-α by unfold α angle; norm_num; ring,
    cos_two_pi_sub, sin_two_pi_sub, ← tip_side x (-y)]
  simp only [mul_neg,neg_mul]

private lemma side4 (x y : ℝ) : side x y 4 ↔ y ≤ tip x := by
  rw [side, show angle 7 π 4 = α+2*π by unfold α angle; norm_num; ring,
    cos_add_two_pi, sin_add_two_pi, tip_side]

private lemma side5 (x y : ℝ) : side x y 5 ↔ y ≤ mid x := by
  rw [side, show angle 7 π 5 = 3*α+2*π by unfold α angle; norm_num; ring,
    cos_add_two_pi, sin_add_two_pi, mid_side]

private lemma side6 (x y : ℝ) : side x y 6 ↔ y ≤ low x := by
  rw [side, show angle 7 π 6 = (π-2*α)+2*π by unfold α angle; norm_num; ring,
    cos_add_two_pi, sin_add_two_pi, low_side]

theorem chart_mem (θ : ℝ) (p : ℝ × ℝ) :
    Slice.chart θ L V p ∈ polygon 7 0 1 θ ↔ p ∈ Slice.region d width := by
  rw [Slice.chart_sides]
  change (∀ i, side p.1 p.2 i) ↔ _
  constructor
  · intro h
    have h1 := (side3 _ _).mp (h 3)
    have h2 := (side4 _ _).mp (h 4)
    have hd : p.1 ≤ d := by
      have he := tip_d
      unfold tip at h1 h2 he
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_right _ rp
      linarith
    exact ⟨⟨(side0 _ _).mp (h 0),hd⟩,
      neg_le.mp (le_min ((side1 _ _).mp (h 1)) (le_min ((side2 _ _).mp (h 2)) h1)),
      le_min ((side6 _ _).mp (h 6)) (le_min ((side5 _ _).mp (h 5)) h2)⟩
  · intro h i
    have hn := le_min_iff.mp (show -p.2 ≤ width p.1 from neg_le.mp h.2.1)
    have hp := le_min_iff.mp h.2.2
    fin_cases i
    · exact (side0 _ _).mpr h.1.1
    · exact (side1 _ _).mpr hn.1
    · exact (side2 _ _).mpr (le_min_iff.mp hn.2).1
    · exact (side3 _ _).mpr (le_min_iff.mp hn.2).2
    · exact (side4 _ _).mpr (le_min_iff.mp hp.2).2
    · exact (side5 _ _).mpr (le_min_iff.mp hp.2).1
    · exact (side6 _ _).mpr hp.1

end RegularMix.Seven
end
