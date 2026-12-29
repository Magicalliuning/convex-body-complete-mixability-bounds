import TriJ0Data
noncomputable section
namespace PentMix.Table.Param.Skew3.J0
open PentMix.Table.Param PentMix.Table.Param.Skew3 Bi
lemma chart_d : eq (fChart 9 8 d_uv) d_pq = true := by decide +kernel
lemma pp_d : pp d_pq = true := by decide +kernel
lemma d_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < val (U_pq p q) (V_pq p q) d_uv :=
  pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_d pp_d
lemma pf_eq_0 : eq pf_0 ((times [[1]] [[1,1],[1,-1]])) = true := by decide +kernel
lemma pf_pos_0 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u) :
    0 < val u v pf_0 := by
  have hv : 0 < v := pos_of_mul_pos_left (hu.trans hband) (by linarith : (0 : ℝ) ≤ 1 + u)
  have hv1 : v < 1 := hvu.trans hu1
  have hD : 0 < 1 + u + v - u * v := R_pos hu hu1 hv hv1
  rw [verified _ _ pf_eq_0]
  have h0 : (0 : ℝ) < (1 : ℝ) := by norm_num
  have hp' : 0 < ((1 : ℝ) * (1 + u + v - u * v)) := (mul_pos h0 (hD))
  have he : val u v ((times [[1]] [[1,1],[1,-1]])) = ((1 : ℝ) * (1 + u + v - u * v)) := by
    simp only [times_apply, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
  linarith only [hp', he]
lemma pf_eq_1 : eq pf_1 ((times [[1]] [[1,1],[1,-1]])) = true := by decide +kernel
lemma pf_pos_1 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u) :
    0 < val u v pf_1 := by
  have hv : 0 < v := pos_of_mul_pos_left (hu.trans hband) (by linarith : (0 : ℝ) ≤ 1 + u)
  have hv1 : v < 1 := hvu.trans hu1
  have hD : 0 < 1 + u + v - u * v := R_pos hu hu1 hv hv1
  rw [verified _ _ pf_eq_1]
  have h0 : (0 : ℝ) < (1 : ℝ) := by norm_num
  have hp' : 0 < ((1 : ℝ) * (1 + u + v - u * v)) := (mul_pos h0 (hD))
  have he : val u v ((times [[1]] [[1,1],[1,-1]])) = ((1 : ℝ) * (1 + u + v - u * v)) := by
    simp only [times_apply, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
  linarith only [hp', he]
lemma pf_eq_2 : eq pf_2 ((times (times (times (times (times (times [[3]] [[1],[-1]]) [[1,1],[1,-1]]) [[1,1],[1,-1]]) [[1,1],[1,-1]]) [[1],[1]]) [[0,1],[-1,1]])) = true := by decide +kernel
lemma pf_pos_2 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u) :
    0 < val u v pf_2 := by
  have hv : 0 < v := pos_of_mul_pos_left (hu.trans hband) (by linarith : (0 : ℝ) ≤ 1 + u)
  have hv1 : v < 1 := hvu.trans hu1
  have hD : 0 < 1 + u + v - u * v := R_pos hu hu1 hv hv1
  rw [verified _ _ pf_eq_2]
  have h0 : (0 : ℝ) < (3 : ℝ) := by norm_num
  have hp' : 0 < (((((((3 : ℝ) * (1 - u)) * (1 + u + v - u * v)) * (1 + u + v - u * v)) * (1 + u + v - u * v)) * (1 + u)) * (v - u + u * v)) := (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h0 (sub_pos.mpr hu1)) (hD)) (hD)) (hD)) (by linarith only [hu])) (by linarith only [hband]))
  have he : val u v ((times (times (times (times (times (times [[3]] [[1],[-1]]) [[1,1],[1,-1]]) [[1,1],[1,-1]]) [[1,1],[1,-1]]) [[1],[1]]) [[0,1],[-1,1]])) = (((((((3 : ℝ) * (1 - u)) * (1 + u + v - u * v)) * (1 + u + v - u * v)) * (1 + u + v - u * v)) * (1 + u)) * (v - u + u * v)) := by
    simp only [times_apply, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
  linarith only [hp', he]
lemma pf_eq_3 : eq pf_3 ((times [[1]] [[1,1],[1,-1]])) = true := by decide +kernel
lemma pf_pos_3 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u) :
    0 < val u v pf_3 := by
  have hv : 0 < v := pos_of_mul_pos_left (hu.trans hband) (by linarith : (0 : ℝ) ≤ 1 + u)
  have hv1 : v < 1 := hvu.trans hu1
  have hD : 0 < 1 + u + v - u * v := R_pos hu hu1 hv hv1
  rw [verified _ _ pf_eq_3]
  have h0 : (0 : ℝ) < (1 : ℝ) := by norm_num
  have hp' : 0 < ((1 : ℝ) * (1 + u + v - u * v)) := (mul_pos h0 (hD))
  have he : val u v ((times [[1]] [[1,1],[1,-1]])) = ((1 : ℝ) * (1 + u + v - u * v)) := by
    simp only [times_apply, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
  linarith only [hp', he]
lemma pf_eq_4 : eq pf_4 ((times [[1]] [[1,1],[1,-1]])) = true := by decide +kernel
lemma pf_pos_4 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u) :
    0 < val u v pf_4 := by
  have hv : 0 < v := pos_of_mul_pos_left (hu.trans hband) (by linarith : (0 : ℝ) ≤ 1 + u)
  have hv1 : v < 1 := hvu.trans hu1
  have hD : 0 < 1 + u + v - u * v := R_pos hu hu1 hv hv1
  rw [verified _ _ pf_eq_4]
  have h0 : (0 : ℝ) < (1 : ℝ) := by norm_num
  have hp' : 0 < ((1 : ℝ) * (1 + u + v - u * v)) := (mul_pos h0 (hD))
  have he : val u v ((times [[1]] [[1,1],[1,-1]])) = ((1 : ℝ) * (1 + u + v - u * v)) := by
    simp only [times_apply, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
  linarith only [hp', he]
lemma pf_eq_5 : eq pf_5 ((times (times (times (times (times [[3]] [[1],[-1]]) [[1,1],[1,-1]]) [[1,1],[1,-1]]) [[1,1],[1,-1]]) [[1],[1]])) = true := by decide +kernel
lemma pf_pos_5 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u) :
    0 < val u v pf_5 := by
  have hv : 0 < v := pos_of_mul_pos_left (hu.trans hband) (by linarith : (0 : ℝ) ≤ 1 + u)
  have hv1 : v < 1 := hvu.trans hu1
  have hD : 0 < 1 + u + v - u * v := R_pos hu hu1 hv hv1
  rw [verified _ _ pf_eq_5]
  have h0 : (0 : ℝ) < (3 : ℝ) := by norm_num
  have hp' : 0 < ((((((3 : ℝ) * (1 - u)) * (1 + u + v - u * v)) * (1 + u + v - u * v)) * (1 + u + v - u * v)) * (1 + u)) := (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h0 (sub_pos.mpr hu1)) (hD)) (hD)) (hD)) (by linarith only [hu]))
  have he : val u v ((times (times (times (times (times [[3]] [[1],[-1]]) [[1,1],[1,-1]]) [[1,1],[1,-1]]) [[1,1],[1,-1]]) [[1],[1]])) = ((((((3 : ℝ) * (1 - u)) * (1 + u + v - u * v)) * (1 + u + v - u * v)) * (1 + u + v - u * v)) * (1 + u)) := by
    simp only [times_apply, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
  linarith only [hp', he]
lemma pf_eq_6 : eq pf_6 ((times [[1]] [[1,1],[1,-1]])) = true := by decide +kernel
lemma pf_pos_6 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u) :
    0 < val u v pf_6 := by
  have hv : 0 < v := pos_of_mul_pos_left (hu.trans hband) (by linarith : (0 : ℝ) ≤ 1 + u)
  have hv1 : v < 1 := hvu.trans hu1
  have hD : 0 < 1 + u + v - u * v := R_pos hu hu1 hv hv1
  rw [verified _ _ pf_eq_6]
  have h0 : (0 : ℝ) < (1 : ℝ) := by norm_num
  have hp' : 0 < ((1 : ℝ) * (1 + u + v - u * v)) := (mul_pos h0 (hD))
  have he : val u v ((times [[1]] [[1,1],[1,-1]])) = ((1 : ℝ) * (1 + u + v - u * v)) := by
    simp only [times_apply, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
  linarith only [hp', he]
lemma pf_eq_7 : eq pf_7 ((times [[1]] [[1,1],[1,-1]])) = true := by decide +kernel
lemma pf_pos_7 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u) :
    0 < val u v pf_7 := by
  have hv : 0 < v := pos_of_mul_pos_left (hu.trans hband) (by linarith : (0 : ℝ) ≤ 1 + u)
  have hv1 : v < 1 := hvu.trans hu1
  have hD : 0 < 1 + u + v - u * v := R_pos hu hu1 hv hv1
  rw [verified _ _ pf_eq_7]
  have h0 : (0 : ℝ) < (1 : ℝ) := by norm_num
  have hp' : 0 < ((1 : ℝ) * (1 + u + v - u * v)) := (mul_pos h0 (hD))
  have he : val u v ((times [[1]] [[1,1],[1,-1]])) = ((1 : ℝ) * (1 + u + v - u * v)) := by
    simp only [times_apply, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
  linarith only [hp', he]
lemma pf_eq_8 : eq pf_8 ((times (times (times (times [[3]] [[1,1],[1,-1]]) [[1,1],[1,-1]]) [[1,1],[1,-1]]) [[1],[1]])) = true := by decide +kernel
lemma pf_pos_8 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u) :
    0 < val u v pf_8 := by
  have hv : 0 < v := pos_of_mul_pos_left (hu.trans hband) (by linarith : (0 : ℝ) ≤ 1 + u)
  have hv1 : v < 1 := hvu.trans hu1
  have hD : 0 < 1 + u + v - u * v := R_pos hu hu1 hv hv1
  rw [verified _ _ pf_eq_8]
  have h0 : (0 : ℝ) < (3 : ℝ) := by norm_num
  have hp' : 0 < (((((3 : ℝ) * (1 + u + v - u * v)) * (1 + u + v - u * v)) * (1 + u + v - u * v)) * (1 + u)) := (mul_pos (mul_pos (mul_pos (mul_pos h0 (hD)) (hD)) (hD)) (by linarith only [hu]))
  have he : val u v ((times (times (times (times [[3]] [[1,1],[1,-1]]) [[1,1],[1,-1]]) [[1,1],[1,-1]]) [[1],[1]])) = (((((3 : ℝ) * (1 + u + v - u * v)) * (1 + u + v - u * v)) * (1 + u + v - u * v)) * (1 + u)) := by
    simp only [times_apply, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
  linarith only [hp', he]
lemma pf_eq_9 : eq pf_9 ((times [[1]] [[1,1],[1,-1]])) = true := by decide +kernel
lemma pf_pos_9 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u) :
    0 < val u v pf_9 := by
  have hv : 0 < v := pos_of_mul_pos_left (hu.trans hband) (by linarith : (0 : ℝ) ≤ 1 + u)
  have hv1 : v < 1 := hvu.trans hu1
  have hD : 0 < 1 + u + v - u * v := R_pos hu hu1 hv hv1
  rw [verified _ _ pf_eq_9]
  have h0 : (0 : ℝ) < (1 : ℝ) := by norm_num
  have hp' : 0 < ((1 : ℝ) * (1 + u + v - u * v)) := (mul_pos h0 (hD))
  have he : val u v ((times [[1]] [[1,1],[1,-1]])) = ((1 : ℝ) * (1 + u + v - u * v)) := by
    simp only [times_apply, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
  linarith only [hp', he]
lemma pf_eq_10 : eq pf_10 ((times [[1]] [[1,1],[1,-1]])) = true := by decide +kernel
lemma pf_pos_10 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u) :
    0 < val u v pf_10 := by
  have hv : 0 < v := pos_of_mul_pos_left (hu.trans hband) (by linarith : (0 : ℝ) ≤ 1 + u)
  have hv1 : v < 1 := hvu.trans hu1
  have hD : 0 < 1 + u + v - u * v := R_pos hu hu1 hv hv1
  rw [verified _ _ pf_eq_10]
  have h0 : (0 : ℝ) < (1 : ℝ) := by norm_num
  have hp' : 0 < ((1 : ℝ) * (1 + u + v - u * v)) := (mul_pos h0 (hD))
  have he : val u v ((times [[1]] [[1,1],[1,-1]])) = ((1 : ℝ) * (1 + u + v - u * v)) := by
    simp only [times_apply, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
  linarith only [hp', he]
lemma pf_eq_11 : eq pf_11 ((times (times (times [[1]] [[0],[1]]) [[1,1],[1,-1]]) [[1,1],[1,-1]])) = true := by decide +kernel
lemma pf_pos_11 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u) :
    0 < val u v pf_11 := by
  have hv : 0 < v := pos_of_mul_pos_left (hu.trans hband) (by linarith : (0 : ℝ) ≤ 1 + u)
  have hv1 : v < 1 := hvu.trans hu1
  have hD : 0 < 1 + u + v - u * v := R_pos hu hu1 hv hv1
  rw [verified _ _ pf_eq_11]
  have h0 : (0 : ℝ) < (1 : ℝ) := by norm_num
  have hp' : 0 < ((((1 : ℝ) * u) * (1 + u + v - u * v)) * (1 + u + v - u * v)) := (mul_pos (mul_pos (mul_pos h0 (hu)) (hD)) (hD))
  have he : val u v ((times (times (times [[1]] [[0],[1]]) [[1,1],[1,-1]]) [[1,1],[1,-1]])) = ((((1 : ℝ) * u) * (1 + u + v - u * v)) * (1 + u + v - u * v)) := by
    simp only [times_apply, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
  linarith only [hp', he]
lemma pf_eq_12 : eq pf_12 ((times (times [[1]] [[1,1],[1,-1]]) [[1],[1]])) = true := by decide +kernel
lemma pf_pos_12 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u) :
    0 < val u v pf_12 := by
  have hv : 0 < v := pos_of_mul_pos_left (hu.trans hband) (by linarith : (0 : ℝ) ≤ 1 + u)
  have hv1 : v < 1 := hvu.trans hu1
  have hD : 0 < 1 + u + v - u * v := R_pos hu hu1 hv hv1
  rw [verified _ _ pf_eq_12]
  have h0 : (0 : ℝ) < (1 : ℝ) := by norm_num
  have hp' : 0 < (((1 : ℝ) * (1 + u + v - u * v)) * (1 + u)) := (mul_pos (mul_pos h0 (hD)) (by linarith only [hu]))
  have he : val u v ((times (times [[1]] [[1,1],[1,-1]]) [[1],[1]])) = (((1 : ℝ) * (1 + u + v - u * v)) * (1 + u)) := by
    simp only [times_apply, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
  linarith only [hp', he]
lemma pf_eq_13 : eq pf_13 ((times (times (times [[1]] [[0],[1]]) [[1,1],[1,-1]]) [[0,1],[-1,1]])) = true := by decide +kernel
lemma pf_pos_13 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u) :
    0 < val u v pf_13 := by
  have hv : 0 < v := pos_of_mul_pos_left (hu.trans hband) (by linarith : (0 : ℝ) ≤ 1 + u)
  have hv1 : v < 1 := hvu.trans hu1
  have hD : 0 < 1 + u + v - u * v := R_pos hu hu1 hv hv1
  rw [verified _ _ pf_eq_13]
  have h0 : (0 : ℝ) < (1 : ℝ) := by norm_num
  have hp' : 0 < ((((1 : ℝ) * u) * (1 + u + v - u * v)) * (v - u + u * v)) := (mul_pos (mul_pos (mul_pos h0 (hu)) (hD)) (by linarith only [hband]))
  have he : val u v ((times (times (times [[1]] [[0],[1]]) [[1,1],[1,-1]]) [[0,1],[-1,1]])) = ((((1 : ℝ) * u) * (1 + u + v - u * v)) * (v - u + u * v)) := by
    simp only [times_apply, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
  linarith only [hp', he]
lemma pf_eq_14 : eq pf_14 ((times [[1]] [[1,1],[1,-1]])) = true := by decide +kernel
lemma pf_pos_14 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u) :
    0 < val u v pf_14 := by
  have hv : 0 < v := pos_of_mul_pos_left (hu.trans hband) (by linarith : (0 : ℝ) ≤ 1 + u)
  have hv1 : v < 1 := hvu.trans hu1
  have hD : 0 < 1 + u + v - u * v := R_pos hu hu1 hv hv1
  rw [verified _ _ pf_eq_14]
  have h0 : (0 : ℝ) < (1 : ℝ) := by norm_num
  have hp' : 0 < ((1 : ℝ) * (1 + u + v - u * v)) := (mul_pos h0 (hD))
  have he : val u v ((times [[1]] [[1,1],[1,-1]])) = ((1 : ℝ) * (1 + u + v - u * v)) := by
    simp only [times_apply, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
  linarith only [hp', he]
lemma pf_eq_15 : eq pf_15 ((times [[1]] [[1,1],[1,-1]])) = true := by decide +kernel
lemma pf_pos_15 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u) :
    0 < val u v pf_15 := by
  have hv : 0 < v := pos_of_mul_pos_left (hu.trans hband) (by linarith : (0 : ℝ) ≤ 1 + u)
  have hv1 : v < 1 := hvu.trans hu1
  have hD : 0 < 1 + u + v - u * v := R_pos hu hu1 hv hv1
  rw [verified _ _ pf_eq_15]
  have h0 : (0 : ℝ) < (1 : ℝ) := by norm_num
  have hp' : 0 < ((1 : ℝ) * (1 + u + v - u * v)) := (mul_pos h0 (hD))
  have he : val u v ((times [[1]] [[1,1],[1,-1]])) = ((1 : ℝ) * (1 + u + v - u * v)) := by
    simp only [times_apply, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
  linarith only [hp', he]
lemma pf_eq_16 : eq pf_16 ((times [[1]] [[1,1],[1,-1]])) = true := by decide +kernel
lemma pf_pos_16 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u) :
    0 < val u v pf_16 := by
  have hv : 0 < v := pos_of_mul_pos_left (hu.trans hband) (by linarith : (0 : ℝ) ≤ 1 + u)
  have hv1 : v < 1 := hvu.trans hu1
  have hD : 0 < 1 + u + v - u * v := R_pos hu hu1 hv hv1
  rw [verified _ _ pf_eq_16]
  have h0 : (0 : ℝ) < (1 : ℝ) := by norm_num
  have hp' : 0 < ((1 : ℝ) * (1 + u + v - u * v)) := (mul_pos h0 (hD))
  have he : val u v ((times [[1]] [[1,1],[1,-1]])) = ((1 : ℝ) * (1 + u + v - u * v)) := by
    simp only [times_apply, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
  linarith only [hp', he]
lemma pf_eq_17 : eq pf_17 ((times [[1]] [[1,1],[1,-1]])) = true := by decide +kernel
lemma pf_pos_17 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u) :
    0 < val u v pf_17 := by
  have hv : 0 < v := pos_of_mul_pos_left (hu.trans hband) (by linarith : (0 : ℝ) ≤ 1 + u)
  have hv1 : v < 1 := hvu.trans hu1
  have hD : 0 < 1 + u + v - u * v := R_pos hu hu1 hv hv1
  rw [verified _ _ pf_eq_17]
  have h0 : (0 : ℝ) < (1 : ℝ) := by norm_num
  have hp' : 0 < ((1 : ℝ) * (1 + u + v - u * v)) := (mul_pos h0 (hD))
  have he : val u v ((times [[1]] [[1,1],[1,-1]])) = ((1 : ℝ) * (1 + u + v - u * v)) := by
    simp only [times_apply, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring
  linarith only [hp', he]
lemma T_eq_pfL_0_0 : eq T_0_0 (times pf_0 L_0_0) = true := by decide +kernel
lemma T_eq_pfL_0_1 : eq T_0_1 (times pf_0 L_0_1) = true := by decide +kernel
lemma T_eq_pfL_0_2 : eq T_0_2 (times pf_0 L_0_2) = true := by decide +kernel
lemma T_eq_pfL_0_3 : eq T_0_3 (times pf_0 L_0_3) = true := by decide +kernel
lemma T_eq_pfL_1_0 : eq T_1_0 (times pf_1 L_1_0) = true := by decide +kernel
lemma T_eq_pfL_1_1 : eq T_1_1 (times pf_1 L_1_1) = true := by decide +kernel
lemma T_eq_pfL_1_2 : eq T_1_2 (times pf_1 L_1_2) = true := by decide +kernel
lemma T_eq_pfL_1_3 : eq T_1_3 (times pf_1 L_1_3) = true := by decide +kernel
lemma T_eq_pfL_2_0 : eq T_2_0 (times pf_2 L_2_0) = true := by decide +kernel
lemma T_eq_pfL_2_1 : eq T_2_1 (times pf_2 L_2_1) = true := by decide +kernel
lemma T_eq_pfL_2_2 : eq T_2_2 (times pf_2 L_2_2) = true := by decide +kernel
lemma T_eq_pfL_2_3 : eq T_2_3 (times pf_2 L_2_3) = true := by decide +kernel
lemma T_eq_pfL_3_0 : eq T_3_0 (times pf_3 L_3_0) = true := by decide +kernel
lemma T_eq_pfL_3_1 : eq T_3_1 (times pf_3 L_3_1) = true := by decide +kernel
lemma T_eq_pfL_3_2 : eq T_3_2 (times pf_3 L_3_2) = true := by decide +kernel
lemma T_eq_pfL_3_3 : eq T_3_3 (times pf_3 L_3_3) = true := by decide +kernel
lemma T_eq_pfL_4_0 : eq T_4_0 (times pf_4 L_4_0) = true := by decide +kernel
lemma T_eq_pfL_4_1 : eq T_4_1 (times pf_4 L_4_1) = true := by decide +kernel
lemma T_eq_pfL_4_2 : eq T_4_2 (times pf_4 L_4_2) = true := by decide +kernel
lemma T_eq_pfL_4_3 : eq T_4_3 (times pf_4 L_4_3) = true := by decide +kernel
lemma T_eq_pfL_5_0 : eq T_5_0 (times pf_5 L_5_0) = true := by decide +kernel
lemma T_eq_pfL_5_1 : eq T_5_1 (times pf_5 L_5_1) = true := by decide +kernel
lemma T_eq_pfL_5_2 : eq T_5_2 (times pf_5 L_5_2) = true := by decide +kernel
lemma T_eq_pfL_5_3 : eq T_5_3 (times pf_5 L_5_3) = true := by decide +kernel
lemma T_eq_pfL_6_0 : eq T_6_0 (times pf_6 L_6_0) = true := by decide +kernel
lemma T_eq_pfL_6_1 : eq T_6_1 (times pf_6 L_6_1) = true := by decide +kernel
lemma T_eq_pfL_6_2 : eq T_6_2 (times pf_6 L_6_2) = true := by decide +kernel
lemma T_eq_pfL_6_3 : eq T_6_3 (times pf_6 L_6_3) = true := by decide +kernel
lemma T_eq_pfL_7_0 : eq T_7_0 (times pf_7 L_7_0) = true := by decide +kernel
lemma T_eq_pfL_7_1 : eq T_7_1 (times pf_7 L_7_1) = true := by decide +kernel
lemma T_eq_pfL_7_2 : eq T_7_2 (times pf_7 L_7_2) = true := by decide +kernel
lemma T_eq_pfL_7_3 : eq T_7_3 (times pf_7 L_7_3) = true := by decide +kernel
lemma T_eq_pfL_8_0 : eq T_8_0 (times pf_8 L_8_0) = true := by decide +kernel
lemma T_eq_pfL_8_1 : eq T_8_1 (times pf_8 L_8_1) = true := by decide +kernel
lemma T_eq_pfL_8_2 : eq T_8_2 (times pf_8 L_8_2) = true := by decide +kernel
lemma T_eq_pfL_8_3 : eq T_8_3 (times pf_8 L_8_3) = true := by decide +kernel
lemma T_eq_pfL_9_0 : eq T_9_0 (times pf_9 L_9_0) = true := by decide +kernel
lemma T_eq_pfL_9_1 : eq T_9_1 (times pf_9 L_9_1) = true := by decide +kernel
lemma T_eq_pfL_9_2 : eq T_9_2 (times pf_9 L_9_2) = true := by decide +kernel
lemma T_eq_pfL_9_3 : eq T_9_3 (times pf_9 L_9_3) = true := by decide +kernel
lemma T_eq_pfL_10_0 : eq T_10_0 (times pf_10 L_10_0) = true := by decide +kernel
lemma T_eq_pfL_10_1 : eq T_10_1 (times pf_10 L_10_1) = true := by decide +kernel
lemma T_eq_pfL_10_2 : eq T_10_2 (times pf_10 L_10_2) = true := by decide +kernel
lemma T_eq_pfL_10_3 : eq T_10_3 (times pf_10 L_10_3) = true := by decide +kernel
lemma T_eq_pfL_11_0 : eq T_11_0 (times pf_11 L_11_0) = true := by decide +kernel
lemma T_eq_pfL_11_1 : eq T_11_1 (times pf_11 L_11_1) = true := by decide +kernel
lemma T_eq_pfL_11_2 : eq T_11_2 (times pf_11 L_11_2) = true := by decide +kernel
lemma T_eq_pfL_11_3 : eq T_11_3 (times pf_11 L_11_3) = true := by decide +kernel
lemma T_eq_pfL_12_0 : eq T_12_0 (times pf_12 L_12_0) = true := by decide +kernel
lemma T_eq_pfL_12_1 : eq T_12_1 (times pf_12 L_12_1) = true := by decide +kernel
lemma T_eq_pfL_12_2 : eq T_12_2 (times pf_12 L_12_2) = true := by decide +kernel
lemma T_eq_pfL_12_3 : eq T_12_3 (times pf_12 L_12_3) = true := by decide +kernel
lemma T_eq_pfL_13_0 : eq T_13_0 (times pf_13 L_13_0) = true := by decide +kernel
lemma T_eq_pfL_13_1 : eq T_13_1 (times pf_13 L_13_1) = true := by decide +kernel
lemma T_eq_pfL_13_2 : eq T_13_2 (times pf_13 L_13_2) = true := by decide +kernel
lemma T_eq_pfL_13_3 : eq T_13_3 (times pf_13 L_13_3) = true := by decide +kernel
lemma T_eq_pfL_14_0 : eq T_14_0 (times pf_14 L_14_0) = true := by decide +kernel
lemma T_eq_pfL_14_1 : eq T_14_1 (times pf_14 L_14_1) = true := by decide +kernel
lemma T_eq_pfL_14_2 : eq T_14_2 (times pf_14 L_14_2) = true := by decide +kernel
lemma T_eq_pfL_14_3 : eq T_14_3 (times pf_14 L_14_3) = true := by decide +kernel
lemma T_eq_pfL_15_0 : eq T_15_0 (times pf_15 L_15_0) = true := by decide +kernel
lemma T_eq_pfL_15_1 : eq T_15_1 (times pf_15 L_15_1) = true := by decide +kernel
lemma T_eq_pfL_15_2 : eq T_15_2 (times pf_15 L_15_2) = true := by decide +kernel
lemma T_eq_pfL_15_3 : eq T_15_3 (times pf_15 L_15_3) = true := by decide +kernel
lemma T_eq_pfL_16_0 : eq T_16_0 (times pf_16 L_16_0) = true := by decide +kernel
lemma T_eq_pfL_16_1 : eq T_16_1 (times pf_16 L_16_1) = true := by decide +kernel
lemma T_eq_pfL_16_2 : eq T_16_2 (times pf_16 L_16_2) = true := by decide +kernel
lemma T_eq_pfL_16_3 : eq T_16_3 (times pf_16 L_16_3) = true := by decide +kernel
lemma T_eq_pfL_17_0 : eq T_17_0 (times pf_17 L_17_0) = true := by decide +kernel
lemma T_eq_pfL_17_1 : eq T_17_1 (times pf_17 L_17_1) = true := by decide +kernel
lemma T_eq_pfL_17_2 : eq T_17_2 (times pf_17 L_17_2) = true := by decide +kernel
lemma T_eq_pfL_17_3 : eq T_17_3 (times pf_17 L_17_3) = true := by decide +kernel
end PentMix.Table.Param.Skew3.J0
