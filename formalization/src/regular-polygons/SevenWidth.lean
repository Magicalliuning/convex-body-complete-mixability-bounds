import SevenNumbers

/-! Lipschitz control of the two left-hand segments, and the exact
linear vanishing at the right-hand endpoint. -/
noncomputable section
open Set
namespace RegularMix.Seven

lemma width_cont : Continuous width := by unfold width low mid tip; fun_prop

private lemma crossing1 (x : ℝ) : low x - mid x = (u-v)*(x-b) := by
  have hl := low_b
  have hm := mid_b
  unfold low mid at *
  linarith

private lemma crossing2 (x : ℝ) : mid x - tip x = (v+r)*(x-c) := by
  have hm := mid_c
  have ht := tip_c
  unfold mid tip at *
  linarith

lemma width_low {x : ℝ} (h : x ≤ b) : width x = low x := by
  have he : low x ≤ mid x := by
    rw [← sub_nonpos, crossing1]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [up,vb.2]) (sub_nonpos.mpr h)
  have he' : mid x ≤ tip x := by
    rw [← sub_nonpos, crossing2]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [vb.1, rb])
      (sub_nonpos.mpr (h.trans bc.le))
  exact min_eq_left (le_min he (he.trans he'))

lemma width_mid {x : ℝ} (hl : b ≤ x) (hu : x ≤ c) : width x = mid x := by
  have he : mid x ≤ low x := by
    rw [← sub_nonneg, crossing1]
    exact mul_nonneg (by linarith [up,vb.2]) (sub_nonneg.mpr hl)
  have he' : mid x ≤ tip x := by
    rw [← sub_nonpos, crossing2]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [vb.1,rb]) (sub_nonpos.mpr hu)
  rw [width, min_eq_left he', min_eq_right he]

lemma width_tip {x : ℝ} (hl : c ≤ x) : width x = tip x := by
  have he : mid x ≤ low x := by
    rw [← sub_nonneg, crossing1]
    exact mul_nonneg (by linarith [up,vb.2]) (sub_nonneg.mpr (bc.le.trans hl))
  have he' : tip x ≤ mid x := by
    rw [← sub_nonneg, crossing2]
    exact mul_nonneg (by linarith [vb.1,rb]) (sub_nonneg.mpr hl)
  rw [width, min_eq_right he', min_eq_right (he'.trans he)]

lemma width_tail {x : ℝ} (hx : c ≤ x) : width x = r*(d-x) := by
  rw [width_tip hx]
  have h := tip_d
  unfold tip at *
  linarith

lemma width_max (x : ℝ) : width x ≤ H := by
  rcases le_total x b with h|h
  · rw [width_low h, ← low_b]
    exact add_le_add_left (mul_le_mul_of_nonneg_left h up.le) _
  · apply (min_le_of_right_le (min_le_of_left_le _))
    rw [← mid_b]
    exact add_le_add_left (mul_le_mul_of_nonpos_left h vb.2.le) _

lemma middle_lower {x : ℝ} (hl : b ≤ x) (hu : x ≤ c) : t ≤ width x := by
  rw [width_mid hl hu]
  have h := mid_c
  unfold mid at *
  linarith [mul_le_mul_of_nonpos_left hu vb.2.le]

lemma body_lower {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ c) : 1 ≤ width x := by
  rcases le_total x b with h|h
  · rw [width_low h, low]
    linarith [mul_nonneg up.le hl]
  · linarith [middle_lower h hu,t_loose]

lemma width_nonneg (x : ℝ) (hx : x ∈ Icc (0:ℝ) d) : 0 ≤ width x := by
  rcases le_total x c with h|h
  · exact zero_le_one.trans (body_lower hx.1 h)
  · rw [width_tail h]
    exact mul_nonneg rp.le (sub_nonneg.mpr hx.2)

lemma positive_slice : ∃ x ∈ Ioo (0:ℝ) d, 0 < width x :=
  ⟨b, ⟨b0,bc.trans cd⟩, by rw [width_low le_rfl,low_b]; exact Hpos⟩

lemma body_pair {y z : ℝ} (hy : y ∈ Icc (0:ℝ) c) (hz : z ∈ Icc (0:ℝ) c)
    (hs : 2*a ≤ y + z) : H ≤ width y + width z := by
  have ht : H < t+1 := by unfold H; linarith [tsq_u,tl]
  rcases le_total b y with h|h
  · linarith [middle_lower h hy.2, body_lower hz.1 hz.2]
  rcases le_total b z with k|k
  · linarith [body_lower hy.1 hy.2, middle_lower k hz.2]
  rw [width_low h, width_low k, low, low]
  have h1 : 1 ≤ y+z := by unfold a at hs; linarith [tl]
  have h2 := mul_le_mul (show 9/10 ≤ u from ub.1.le) h1 zero_le_one up.le
  unfold H
  linarith [tsq_u]

lemma body_lip {y z : ℝ} (hz : z ≤ c) {p : ℝ} (h1 : y-z ≤ p) (h2 : z-y ≤ p) :
    width y - width z ≤ 19/20*p := by
  have hp : 0 ≤ p := by linarith
  rcases le_total z b with h|h
  · have he : width y ≤ low y := min_le_left .. 
    rw [width_low h]
    unfold low at *
    linarith [mul_le_mul_of_nonneg_left h1 up.le, mul_le_mul_of_nonneg_right ub.2.le hp]
  · have he : width y ≤ mid y := (min_le_right ..).trans (min_le_left ..)
    rw [width_mid h hz]
    unfold mid at *
    linarith [mul_le_mul_of_nonpos_left h2 vb.2.le,
      mul_le_mul_of_nonneg_right vb.1.le hp]

end RegularMix.Seven
end
