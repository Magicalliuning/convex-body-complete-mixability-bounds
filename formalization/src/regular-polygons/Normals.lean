import Chart

/-! Each of the five outward normal inequalities, after the affine substitution. -/
noncomputable section
open Real
namespace RegularMix.P5

lemma cos36 : cos (Real.pi/5) = (1+t)/2 := by
  rw [Real.cos_pi_div_five]
  unfold t
  ring

lemma cos72 : cos (2*(Real.pi/5)) = t/2 := by
  rw [Real.cos_two_mul, cos36]
  linear_combination golden / 2

lemma mul_sin36 : H * sin (Real.pi/5) = (2-t)/2 := by
  have h := Real.sin_sq_add_cos_sq (Real.pi/5)
  rw [cos36] at h
  unfold H
  linear_combination 2*h - golden/2

lemma mul_sin72 : H * sin (2*(Real.pi/5)) = L/2 := by
  rw [Real.sin_two_mul, cos36]
  unfold L
  linear_combination (1+t)*mul_sin36 - golden/2

private lemma scaled_nonpos {s v : ℝ} (h : 0 < s) : s*v ≤ 0 ↔ v ≤ 0 := by
  constructor
  · intro hg
    by_contra! hv
    exact (mul_pos h hv).not_ge hg
  · exact mul_nonpos_of_nonneg_of_nonpos h.le

private lemma left_side (x y : ℝ) :
    ((L*x-1)*(-(t/2)) + H*y*sin (2*(Real.pi/5)) ≤ 1) ↔ y ≤ t*(1+x) := by
  have h : (L*x-1)*(-(t/2)) + H*y*sin (2*(Real.pi/5)) - 1 =
      L/2 * (y - t*(1+x)) := by
    have ht : L*t = 2-t := by unfold L; linear_combination 2 * golden
    linear_combination y*mul_sin72 + ht/2
  rw [← sub_nonpos, h, scaled_nonpos (half_pos L_pos), sub_nonpos]

private lemma right_side (x y : ℝ) :
    ((L*x-1)*((1+t)/2) + H*y*sin (Real.pi/5) ≤ 1) ↔ y ≤ (2+t)*(1-x) := by
  have h : (L*x-1)*((1+t)/2) + H*y*sin (Real.pi/5) - 1 =
      (2-t)/2 * (y - (2+t)*(1-x)) := by
    unfold L
    linear_combination y*mul_sin36 + ((3*x-1)/2)*golden
  rw [← sub_nonpos, h, scaled_nonpos (by linarith [t_lt] : 0 < (2-t)/2),
    sub_nonpos]

def side (x y : ℝ) (j : Fin 5) : Prop :=
  (L*x-1) * cos (angle 5 Real.pi j) + H*y * sin (angle 5 Real.pi j) ≤ 1

lemma side0 (x y : ℝ) : side x y 0 ↔ 0 ≤ x := by
  unfold side angle
  norm_num
  constructor
  · intro h
    apply nonneg_of_mul_nonneg_right _ L_pos
    linarith
  · intro h
    linarith [mul_nonneg L_pos.le h]

lemma side1 (x y : ℝ) : side x y 1 ↔ -y ≤ t*(1+x) := by
  have ha : angle 5 Real.pi 1 = 2*(Real.pi/5) + Real.pi := by unfold angle; norm_num; ring
  rw [side, ha, Real.cos_add_pi, Real.sin_add_pi, cos72, ← left_side x (-y)]
  simp only [mul_neg, neg_mul]

lemma side2 (x y : ℝ) : side x y 2 ↔ -y ≤ (2+t)*(1-x) := by
  have ha : angle 5 Real.pi 2 = 2*Real.pi - Real.pi/5 := by unfold angle; norm_num; ring
  rw [side, ha, Real.cos_two_pi_sub, Real.sin_two_pi_sub, cos36, ← right_side x (-y)]
  simp only [mul_neg, neg_mul]

lemma side3 (x y : ℝ) : side x y 3 ↔ y ≤ (2+t)*(1-x) := by
  have ha : angle 5 Real.pi 3 = Real.pi/5 + 2*Real.pi := by unfold angle; norm_num; ring
  rw [side, ha, Real.cos_add_two_pi, Real.sin_add_two_pi, cos36, right_side]

lemma side4 (x y : ℝ) : side x y 4 ↔ y ≤ t*(1+x) := by
  have ha : angle 5 Real.pi 4 = Real.pi - 2*(Real.pi/5) + 2*Real.pi := by
    unfold angle
    norm_num
    ring
  rw [side, ha, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_pi_sub, Real.sin_pi_sub,
    cos72, left_side]

lemma polygon_side (θ : ℝ) (w : ℝ × ℝ) :
    place θ w ∈ polygon 5 0 1 θ ↔ ∀ j, side w.1 w.2 j := by
  unfold polygon side
  rw [Set.mem_ofPred_eq, place_eq]
  apply forall_congr'
  intro j
  have he : angle 5 θ j = (θ-Real.pi) + angle 5 Real.pi j := by unfold angle; ring
  change (rotate _ _ _ 0 - 0)*_ + (rotate _ _ _ 1 - 0)*_ ≤ _ ↔ _
  rw [sub_zero, sub_zero, he, rot_proj]

end RegularMix.P5
