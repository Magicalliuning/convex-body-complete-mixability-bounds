import Direct

/-! Quantitative rotation choices for three and five copies.
The extremal positive-ratio angle occurs at k = 13 or 26.
The other odd cases 11, 17 and 23 use the signed criterion in Parity. -/
noncomputable section
open Real
namespace RegularMix.Rest

private lemma angle_third {d : ℝ} (ha : 0 ≤ d) (hb : d ≤ 1612/10000) :
    7072/10000 ≤ -2 * cos (2*π/3-d) ∧ -2 * cos (2*π/3-d) ≤ 1 := by
  have hc : cos (2*π/3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π/3 by ring, cos_pi_sub, cos_pi_div_three]
  have hs : sin (2*π/3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π/3 by ring, sin_pi_sub, sin_pi_div_three]
  have hsr : √3 ≤ 1733/1000 := by
    apply le_of_lt
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  constructor
  · rw [cos_sub, hc, hs]
    have he := (mul_le_mul_of_nonneg_left ((sin_le ha).trans hb) (sqrt_nonneg 3)).trans
      (mul_le_mul_of_nonneg_right hsr (by norm_num : (0:ℝ) ≤ 1612/10000))
    have ht := pow_le_pow_left₀ ha hb 2
    linarith [one_sub_sq_div_two_le_cos (x := d)]
  · have hm := cos_le_cos_of_nonneg_of_le_pi
      (show 0 ≤ 2 * π / 3 - d by linarith [pi_gt_three]) (by linarith [pi_pos] : 2*π/3 ≤ π)
      (by linarith)
    linarith

lemma three_large {k : ℕ} (hk : 3 ≤ k) (hb : k = 3 ∨ k = 9 ∨ (13 ≤ k ∧ k % 3 ≠ 2) ∨ 26 ≤ k)
    (θ : ℝ) : Joint (polygon k 0 1 θ) 3 0 := by
  let j := k / 3
  have hm : 13 * k ≤ 39 * j + k := by unfold j; omega
  have hu : (3:ℝ) * j ≤ k := by exact_mod_cast (show 3 * j ≤ k by unfold j; omega)
  have hl : (13:ℝ)*k ≤ 39*j + k := by exact_mod_cast hm
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let d := 2*π/3 - step k j
  have hd : 0 ≤ d := by
    unfold d step
    rw [Int.cast_natCast, sub_nonneg, div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hu pi_pos.le]
  have hd' : d ≤ 1612/10000 := by
    have h1 : d ≤ 2*π/39 := by
      unfold d step
      rw [Int.cast_natCast, sub_le_comm, le_div_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_left hl pi_pos.le]
    linarith [pi_lt_d4]
  have h := angle_third hd hd'
  rw [show 2*π/3 - d = step k j by unfold d; ring] at h
  exact three_of_pair hk j (-2 * cos (step k j)) (by ring) (by linarith [h.1]) h.2
    (by nlinarith [h.1]) θ

private lemma near_pi {k : ℕ} (hk : 13 ≤ k) :
    -1 ≤ cos (step k (k/2 : ℕ)) ∧ cos (step k (k/2 : ℕ)) ≤ -97/100 := by
  let j := k / 2
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hl : (12:ℝ)*k ≤ 26*j := by exact_mod_cast (show 12*k ≤ 26*j by unfold j; omega)
  have hu : 2*(j:ℝ) ≤ k := by exact_mod_cast (show 2*j ≤ k by unfold j; omega)
  have hlo : π - π/13 ≤ step k j := by
    unfold step
    rw [Int.cast_natCast, le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hl pi_pos.le]
  have hhi : step k j ≤ π := by
    unfold step
    rw [Int.cast_natCast, div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hu pi_pos.le]
  refine ⟨neg_one_le_cos _, ?_⟩
  have hc := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0 ≤ π - π/13) hhi hlo
  rw [cos_pi_sub] at hc
  have hb := pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2
  linarith [one_sub_sq_div_two_le_cos (x := π/13)]

lemma five_large {k : ℕ} (hk : 13 ≤ k) (he : k ≠ 17) (θ : ℝ) :
    Joint (polygon k 0 1 θ) 5 0 := by
  let l := k/6
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hl : (k:ℝ) ≤ 8*l := by exact_mod_cast (show k ≤ 8*l by unfold l; omega)
  have hu : 6*(l:ℝ) ≤ k := by exact_mod_cast (show 6*l ≤ k by unfold l; omega)
  have hlo : π/4 ≤ step k l := by
    unfold step
    rw [Int.cast_natCast, le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hl pi_pos.le]
  have hhi : step k l ≤ π/3 := by
    unfold step
    rw [Int.cast_natCast, div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hu pi_pos.le]
  have hc := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0 ≤ π/4)
    (by linarith [pi_pos] : step k l ≤ π) hlo
  have hd := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0 ≤ step k l)
    (by linarith [pi_pos] : π/3 ≤ π) hhi
  rw [cos_pi_div_four] at hc
  rw [cos_pi_div_three] at hd
  have hs : √2 < 36 / 25 := by
    rw [sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  exact five_of_pairs (by omega) (k/2 : ℕ) l
    (-2 * cos (step k (k/2 : ℕ)) - 2 * cos (step k l)) (by ring)
    (by linarith [(near_pi hk).2]) (by linarith [(near_pi hk).1]) θ

lemma five_seventeen (θ : ℝ) : Joint (polygon 17 0 1 θ) 5 0 := by
  let a := 3*π/17
  have he : step 17 7 = π-a := by unfold step a; norm_num; ring
  have he' : step 17 3 = 2*a := by unfold step a; norm_num; ring
  have hu : cos a ≤ 87/100 := by
    have h := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π/6 by positivity)
      (show a ≤ π by unfold a; linarith [pi_pos]) (by unfold a; linarith [pi_pos])
    rw [cos_pi_div_six] at h
    have h' : √3 < 174 / 100 := by rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hl : 84/100 ≤ cos a := by
    have hb : a ≤ 56/100 := by unfold a; linarith [pi_lt_d2]
    have hp : 0 ≤ a := by unfold a; positivity
    linarith [pow_le_pow_left₀ hp hb 2, one_sub_sq_div_two_le_cos (x := a)]
  refine five_of_pairs (by decide) 7 3 (2*cos a - 2*(2*cos a^2-1)) ?_ ?_ ?_ θ
  · rw [he, he', cos_pi_sub, cos_two_mul]; ring
  · nlinarith
  · nlinarith

lemma five_nine (θ : ℝ) : Joint (polygon 9 0 1 θ) 5 0 := by
  have he : step 9 3 = π-π/3 := by unfold step; norm_num; ring
  have he' : step 9 2 = π/2-π/18 := by unfold step; norm_num; ring
  refine five_of_pairs (by decide) 3 2 (1-2*sin (π/18)) ?_ ?_ ?_ θ
  · rw [he, he', cos_pi_sub, cos_pi_div_three, cos_pi_div_two_sub]; ring
  · linarith [sin_le (show 0 ≤ π/18 by positivity), pi_lt_d2]
  · linarith [sin_nonneg_of_nonneg_of_le_pi (by positivity : 0 ≤ π/18) (by linarith [pi_pos])]

lemma five_five (θ : ℝ) : Joint (polygon 5 0 1 θ) 5 0 := by
  have he : step 5 2 = π-π/5 := by unfold step; norm_num; ring
  have he' : step 5 1 = 2*(π/5) := by unfold step; norm_num; ring
  refine five_of_pairs (by decide) 2 1 1 ?_ (by norm_num) le_rfl θ
  rw [he, he', cos_pi_sub, cos_two_mul, cos_pi_div_five]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

end RegularMix.Rest
end
