import TriJ1
import TriBox1C0
import TriBox1C1
import TriBox1C2
import TriBox1C3
import TriBox1C4
import TriBox1C5
import TriBox1C6
import TriBox1C7
import TriBox1C8
noncomputable section
namespace PentMix.Table.Param.Skew3.Box1
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open PentMix.Table.Param.Skew3 PentMix.Table.Param.Skew3.J1 Bi
private lemma box_nn3 {w0 w1 w2 b0 b1 b2 f0 f1 f2 d : ℝ} (hd : 0 < d)
    (e0 : b0 = d * w0) (e1 : b1 = d * w1) (e2 : b2 = d * w2)
    (h : 0 ≤ b0 * f0 + b1 * f1 + b2 * f2) : 0 ≤ w0 * f0 + w1 * f1 + w2 * f2 := by
  have he : d * (w0 * f0 + w1 * f1 + w2 * f2) = b0 * f0 + b1 * f1 + b2 * f2 := by
    linear_combination -(f0 * e0 + f1 * e1 + f2 * e2)
  rw [← he] at h; exact nonneg_of_mul_nonneg_right h hd
private lemma box_nn4 {w0 w1 w2 w3 b0 b1 b2 b3 f0 f1 f2 f3 d : ℝ} (hd : 0 < d)
    (e0 : b0 = d * w0) (e1 : b1 = d * w1) (e2 : b2 = d * w2) (e3 : b3 = d * w3)
    (h : 0 ≤ b0 * f0 + b1 * f1 + b2 * f2 + b3 * f3) :
    0 ≤ w0 * f0 + w1 * f1 + w2 * f2 + w3 * f3 := by
  have he : d * (w0 * f0 + w1 * f1 + w2 * f2 + w3 * f3) = b0 * f0 + b1 * f1 + b2 * f2 + b3 * f3 := by
    linear_combination -(f0 * e0 + f1 * e1 + f2 * e2 + f3 * e3)
  rw [← he] at h; exact nonneg_of_mul_nonneg_right h hd
lemma F_last_pp : pp F_2 = true := by decide +kernel
lemma F_last_pos {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : 0 < val s t F_2 :=
  pos F_2 F_last_pp hs ht
def Ftab (k : Fin 3) : Poly :=
  match k.val with
  | 0 => F_0
  | 1 => F_1
  | 2 => F_2
  | _ => []
private lemma row_nn_0 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : t / (1 + t) = q) :
    0 ≤ ∑ k : Fin 3, val p q (Wtab ⟨0, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_three]
  rw [show Wtab ⟨0, by omega⟩ (0 : Fin 3) = W_0_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 3) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_0_0 = ((1 + s)^23 * (1 + t)^11) * val p q W_0_0 := by
    have hA := verified _ _ adj_eq_0_0 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_0_0.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_0_0 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨0, by omega⟩ (1 : Fin 3) = W_0_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 3) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_0_1 = ((1 + s)^23 * (1 + t)^11) * val p q W_0_1 := by
    have hA := verified _ _ adj_eq_0_1 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_0_1.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_0_1 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨0, by omega⟩ (2 : Fin 3) = W_0_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 3) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_0_2 = ((1 + s)^23 * (1 + t)^11) * val p q W_0_2 := by
    have hA := verified _ _ adj_eq_0_2 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_0_2.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_0_2 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_0 := Bi.nonneg wt_0 wt_nn_0 hs0 ht0
  rw [← verified _ _ wt_eq_0 s t] at hwt
  rw [times_apply] at hwt
  have hpad : 0 < val s t padP := by
    have : val s t padP = (1 + s)^2 * (1 + t)^2 := by simp [padP, val, atR]; ring
    rw [this]; exact mul_pos (pow_pos (by linarith only [hs0]) 2) (pow_pos (by linarith only [ht0]) 2)
  have hwt' := nonneg_of_mul_nonneg_right hwt hpad
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn3 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 23) (pow_pos (by linarith only [ht0] : (0 : ℝ) < 1 + t) 11)) hW0 hW1 hW2 hwt'
private lemma row_nn_1 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : t / (1 + t) = q) :
    0 ≤ ∑ k : Fin 3, val p q (Wtab ⟨1, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_three]
  rw [show Wtab ⟨1, by omega⟩ (0 : Fin 3) = W_1_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 3) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_1_0 = ((1 + s)^23 * (1 + t)^11) * val p q W_1_0 := by
    have hA := verified _ _ adj_eq_1_0 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_1_0.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_1_0 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨1, by omega⟩ (1 : Fin 3) = W_1_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 3) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_1_1 = ((1 + s)^23 * (1 + t)^11) * val p q W_1_1 := by
    have hA := verified _ _ adj_eq_1_1 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_1_1.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_1_1 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨1, by omega⟩ (2 : Fin 3) = W_1_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 3) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_1_2 = ((1 + s)^23 * (1 + t)^11) * val p q W_1_2 := by
    have hA := verified _ _ adj_eq_1_2 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_1_2.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_1_2 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_1 := Bi.nonneg wt_1 wt_nn_1 hs0 ht0
  rw [← verified _ _ wt_eq_1 s t] at hwt
  rw [times_apply] at hwt
  have hpad : 0 < val s t padP := by
    have : val s t padP = (1 + s)^2 * (1 + t)^2 := by simp [padP, val, atR]; ring
    rw [this]; exact mul_pos (pow_pos (by linarith only [hs0]) 2) (pow_pos (by linarith only [ht0]) 2)
  have hwt' := nonneg_of_mul_nonneg_right hwt hpad
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn3 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 23) (pow_pos (by linarith only [ht0] : (0 : ℝ) < 1 + t) 11)) hW0 hW1 hW2 hwt'
private lemma row_nn_2 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : t / (1 + t) = q) :
    0 ≤ ∑ k : Fin 3, val p q (Wtab ⟨2, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_three]
  rw [show Wtab ⟨2, by omega⟩ (0 : Fin 3) = W_2_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 3) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_2_0 = ((1 + s)^23 * (1 + t)^11) * val p q W_2_0 := by
    have hA := verified _ _ adj_eq_2_0 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_2_0.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_2_0 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨2, by omega⟩ (1 : Fin 3) = W_2_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 3) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_2_1 = ((1 + s)^23 * (1 + t)^11) * val p q W_2_1 := by
    have hA := verified _ _ adj_eq_2_1 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_2_1.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_2_1 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨2, by omega⟩ (2 : Fin 3) = W_2_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 3) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_2_2 = ((1 + s)^23 * (1 + t)^11) * val p q W_2_2 := by
    have hA := verified _ _ adj_eq_2_2 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_2_2.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_2_2 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_2 := Bi.nonneg wt_2 wt_nn_2 hs0 ht0
  rw [← verified _ _ wt_eq_2 s t] at hwt
  rw [times_apply] at hwt
  have hpad : 0 < val s t padP := by
    have : val s t padP = (1 + s)^2 * (1 + t)^2 := by simp [padP, val, atR]; ring
    rw [this]; exact mul_pos (pow_pos (by linarith only [hs0]) 2) (pow_pos (by linarith only [ht0]) 2)
  have hwt' := nonneg_of_mul_nonneg_right hwt hpad
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn3 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 23) (pow_pos (by linarith only [ht0] : (0 : ℝ) < 1 + t) 11)) hW0 hW1 hW2 hwt'
private lemma row_nn_3 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : t / (1 + t) = q) :
    0 ≤ ∑ k : Fin 3, val p q (Wtab ⟨3, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_three]
  rw [show Wtab ⟨3, by omega⟩ (0 : Fin 3) = W_3_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 3) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_3_0 = ((1 + s)^23 * (1 + t)^11) * val p q W_3_0 := by
    have hA := verified _ _ adj_eq_3_0 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_3_0.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_3_0 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨3, by omega⟩ (1 : Fin 3) = W_3_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 3) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_3_1 = ((1 + s)^23 * (1 + t)^11) * val p q W_3_1 := by
    have hA := verified _ _ adj_eq_3_1 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_3_1.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_3_1 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨3, by omega⟩ (2 : Fin 3) = W_3_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 3) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_3_2 = ((1 + s)^23 * (1 + t)^11) * val p q W_3_2 := by
    have hA := verified _ _ adj_eq_3_2 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_3_2.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_3_2 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_3 := Bi.nonneg wt_3 wt_nn_3 hs0 ht0
  rw [← verified _ _ wt_eq_3 s t] at hwt
  rw [times_apply] at hwt
  have hpad : 0 < val s t padP := by
    have : val s t padP = (1 + s)^2 * (1 + t)^2 := by simp [padP, val, atR]; ring
    rw [this]; exact mul_pos (pow_pos (by linarith only [hs0]) 2) (pow_pos (by linarith only [ht0]) 2)
  have hwt' := nonneg_of_mul_nonneg_right hwt hpad
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn3 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 23) (pow_pos (by linarith only [ht0] : (0 : ℝ) < 1 + t) 11)) hW0 hW1 hW2 hwt'
private lemma row_nn_4 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : t / (1 + t) = q) :
    0 ≤ ∑ k : Fin 3, val p q (Wtab ⟨4, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_three]
  rw [show Wtab ⟨4, by omega⟩ (0 : Fin 3) = W_4_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 3) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_4_0 = ((1 + s)^23 * (1 + t)^11) * val p q W_4_0 := by
    have hA := verified _ _ adj_eq_4_0 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_4_0.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_4_0 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨4, by omega⟩ (1 : Fin 3) = W_4_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 3) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_4_1 = ((1 + s)^23 * (1 + t)^11) * val p q W_4_1 := by
    have hA := verified _ _ adj_eq_4_1 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_4_1.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_4_1 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨4, by omega⟩ (2 : Fin 3) = W_4_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 3) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_4_2 = ((1 + s)^23 * (1 + t)^11) * val p q W_4_2 := by
    have hA := verified _ _ adj_eq_4_2 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_4_2.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_4_2 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_4 := Bi.nonneg wt_4 wt_nn_4 hs0 ht0
  rw [← verified _ _ wt_eq_4 s t] at hwt
  rw [times_apply] at hwt
  have hpad : 0 < val s t padP := by
    have : val s t padP = (1 + s)^2 * (1 + t)^2 := by simp [padP, val, atR]; ring
    rw [this]; exact mul_pos (pow_pos (by linarith only [hs0]) 2) (pow_pos (by linarith only [ht0]) 2)
  have hwt' := nonneg_of_mul_nonneg_right hwt hpad
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn3 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 23) (pow_pos (by linarith only [ht0] : (0 : ℝ) < 1 + t) 11)) hW0 hW1 hW2 hwt'
private lemma row_nn_5 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : t / (1 + t) = q) :
    0 ≤ ∑ k : Fin 3, val p q (Wtab ⟨5, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_three]
  rw [show Wtab ⟨5, by omega⟩ (0 : Fin 3) = W_5_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 3) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_5_0 = ((1 + s)^23 * (1 + t)^11) * val p q W_5_0 := by
    have hA := verified _ _ adj_eq_5_0 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_5_0.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_5_0 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨5, by omega⟩ (1 : Fin 3) = W_5_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 3) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_5_1 = ((1 + s)^23 * (1 + t)^11) * val p q W_5_1 := by
    have hA := verified _ _ adj_eq_5_1 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_5_1.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_5_1 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨5, by omega⟩ (2 : Fin 3) = W_5_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 3) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_5_2 = ((1 + s)^23 * (1 + t)^11) * val p q W_5_2 := by
    have hA := verified _ _ adj_eq_5_2 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_5_2.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_5_2 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_5 := Bi.nonneg wt_5 wt_nn_5 hs0 ht0
  rw [← verified _ _ wt_eq_5 s t] at hwt
  rw [times_apply] at hwt
  have hpad : 0 < val s t padP := by
    have : val s t padP = (1 + s)^2 * (1 + t)^2 := by simp [padP, val, atR]; ring
    rw [this]; exact mul_pos (pow_pos (by linarith only [hs0]) 2) (pow_pos (by linarith only [ht0]) 2)
  have hwt' := nonneg_of_mul_nonneg_right hwt hpad
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn3 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 23) (pow_pos (by linarith only [ht0] : (0 : ℝ) < 1 + t) 11)) hW0 hW1 hW2 hwt'
private lemma row_nn_6 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : t / (1 + t) = q) :
    0 ≤ ∑ k : Fin 3, val p q (Wtab ⟨6, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_three]
  rw [show Wtab ⟨6, by omega⟩ (0 : Fin 3) = W_6_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 3) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_6_0 = ((1 + s)^13 * (1 + t)^6) * val p q W_6_0 := by
    have hA := verified _ _ adj_eq_6_0 s t
    rw [adjOut01_eval 13 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_6_0.all (fun r => decide (r.length ≤ 7)) = true := by decide +kernel
    rw [adjIn01_eval 6 W_6_0 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨6, by omega⟩ (1 : Fin 3) = W_6_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 3) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_6_1 = ((1 + s)^13 * (1 + t)^6) * val p q W_6_1 := by
    have hA := verified _ _ adj_eq_6_1 s t
    rw [adjOut01_eval 13 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_6_1.all (fun r => decide (r.length ≤ 7)) = true := by decide +kernel
    rw [adjIn01_eval 6 W_6_1 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨6, by omega⟩ (2 : Fin 3) = W_6_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 3) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_6_2 = ((1 + s)^13 * (1 + t)^6) * val p q W_6_2 := by
    have hA := verified _ _ adj_eq_6_2 s t
    rw [adjOut01_eval 13 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_6_2.all (fun r => decide (r.length ≤ 7)) = true := by decide +kernel
    rw [adjIn01_eval 6 W_6_2 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_6 := Bi.nonneg wt_6 wt_nn_6 hs0 ht0
  rw [← verified _ _ wt_eq_6 s t] at hwt
  rw [times_apply] at hwt
  have hpad : 0 < val s t padP := by
    have : val s t padP = (1 + s)^2 * (1 + t)^2 := by simp [padP, val, atR]; ring
    rw [this]; exact mul_pos (pow_pos (by linarith only [hs0]) 2) (pow_pos (by linarith only [ht0]) 2)
  have hwt' := nonneg_of_mul_nonneg_right hwt hpad
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn3 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 13) (pow_pos (by linarith only [ht0] : (0 : ℝ) < 1 + t) 6)) hW0 hW1 hW2 hwt'
private lemma row_nn_7 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : t / (1 + t) = q) :
    0 ≤ ∑ k : Fin 3, val p q (Wtab ⟨7, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_three]
  rw [show Wtab ⟨7, by omega⟩ (0 : Fin 3) = W_7_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 3) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_7_0 = ((1 + s)^22 * (1 + t)^11) * val p q W_7_0 := by
    have hA := verified _ _ adj_eq_7_0 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_7_0.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_7_0 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨7, by omega⟩ (1 : Fin 3) = W_7_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 3) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_7_1 = ((1 + s)^22 * (1 + t)^11) * val p q W_7_1 := by
    have hA := verified _ _ adj_eq_7_1 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_7_1.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_7_1 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨7, by omega⟩ (2 : Fin 3) = W_7_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 3) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_7_2 = ((1 + s)^22 * (1 + t)^11) * val p q W_7_2 := by
    have hA := verified _ _ adj_eq_7_2 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_7_2.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_7_2 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_7 := Bi.nonneg wt_7 wt_nn_7 hs0 ht0
  rw [← verified _ _ wt_eq_7 s t] at hwt
  rw [times_apply] at hwt
  have hpad : 0 < val s t padP := by
    have : val s t padP = (1 + s)^2 * (1 + t)^2 := by simp [padP, val, atR]; ring
    rw [this]; exact mul_pos (pow_pos (by linarith only [hs0]) 2) (pow_pos (by linarith only [ht0]) 2)
  have hwt' := nonneg_of_mul_nonneg_right hwt hpad
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn3 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 22) (pow_pos (by linarith only [ht0] : (0 : ℝ) < 1 + t) 11)) hW0 hW1 hW2 hwt'
private lemma row_nn_8 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : t / (1 + t) = q) :
    0 ≤ ∑ k : Fin 3, val p q (Wtab ⟨8, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_three]
  rw [show Wtab ⟨8, by omega⟩ (0 : Fin 3) = W_8_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 3) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_8_0 = ((1 + s)^19 * (1 + t)^10) * val p q W_8_0 := by
    have hA := verified _ _ adj_eq_8_0 s t
    rw [adjOut01_eval 19 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_8_0.all (fun r => decide (r.length ≤ 11)) = true := by decide +kernel
    rw [adjIn01_eval 10 W_8_0 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨8, by omega⟩ (1 : Fin 3) = W_8_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 3) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_8_1 = ((1 + s)^19 * (1 + t)^10) * val p q W_8_1 := by
    have hA := verified _ _ adj_eq_8_1 s t
    rw [adjOut01_eval 19 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_8_1.all (fun r => decide (r.length ≤ 11)) = true := by decide +kernel
    rw [adjIn01_eval 10 W_8_1 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨8, by omega⟩ (2 : Fin 3) = W_8_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 3) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_8_2 = ((1 + s)^19 * (1 + t)^10) * val p q W_8_2 := by
    have hA := verified _ _ adj_eq_8_2 s t
    rw [adjOut01_eval 19 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_8_2.all (fun r => decide (r.length ≤ 11)) = true := by decide +kernel
    rw [adjIn01_eval 10 W_8_2 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_8 := Bi.nonneg wt_8 wt_nn_8 hs0 ht0
  rw [← verified _ _ wt_eq_8 s t] at hwt
  rw [times_apply] at hwt
  have hpad : 0 < val s t padP := by
    have : val s t padP = (1 + s)^2 * (1 + t)^2 := by simp [padP, val, atR]; ring
    rw [this]; exact mul_pos (pow_pos (by linarith only [hs0]) 2) (pow_pos (by linarith only [ht0]) 2)
  have hwt' := nonneg_of_mul_nonneg_right hwt hpad
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn3 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 19) (pow_pos (by linarith only [ht0] : (0 : ℝ) < 1 + t) 10)) hW0 hW1 hW2 hwt'
private lemma row_nn_9 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : t / (1 + t) = q) :
    0 ≤ ∑ k : Fin 3, val p q (Wtab ⟨9, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_three]
  rw [show Wtab ⟨9, by omega⟩ (0 : Fin 3) = W_9_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 3) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_9_0 = ((1 + s)^17 * (1 + t)^8) * val p q W_9_0 := by
    have hA := verified _ _ adj_eq_9_0 s t
    rw [adjOut01_eval 17 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_9_0.all (fun r => decide (r.length ≤ 9)) = true := by decide +kernel
    rw [adjIn01_eval 8 W_9_0 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨9, by omega⟩ (1 : Fin 3) = W_9_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 3) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_9_1 = ((1 + s)^17 * (1 + t)^8) * val p q W_9_1 := by
    have hA := verified _ _ adj_eq_9_1 s t
    rw [adjOut01_eval 17 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_9_1.all (fun r => decide (r.length ≤ 9)) = true := by decide +kernel
    rw [adjIn01_eval 8 W_9_1 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨9, by omega⟩ (2 : Fin 3) = W_9_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 3) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_9_2 = ((1 + s)^17 * (1 + t)^8) * val p q W_9_2 := by
    have hA := verified _ _ adj_eq_9_2 s t
    rw [adjOut01_eval 17 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_9_2.all (fun r => decide (r.length ≤ 9)) = true := by decide +kernel
    rw [adjIn01_eval 8 W_9_2 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_9 := Bi.nonneg wt_9 wt_nn_9 hs0 ht0
  rw [← verified _ _ wt_eq_9 s t] at hwt
  rw [times_apply] at hwt
  have hpad : 0 < val s t padP := by
    have : val s t padP = (1 + s)^2 * (1 + t)^2 := by simp [padP, val, atR]; ring
    rw [this]; exact mul_pos (pow_pos (by linarith only [hs0]) 2) (pow_pos (by linarith only [ht0]) 2)
  have hwt' := nonneg_of_mul_nonneg_right hwt hpad
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn3 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 17) (pow_pos (by linarith only [ht0] : (0 : ℝ) < 1 + t) 8)) hW0 hW1 hW2 hwt'
private lemma row_nn_10 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : t / (1 + t) = q) :
    0 ≤ ∑ k : Fin 3, val p q (Wtab ⟨10, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_three]
  rw [show Wtab ⟨10, by omega⟩ (0 : Fin 3) = W_10_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 3) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_10_0 = ((1 + s)^23 * (1 + t)^11) * val p q W_10_0 := by
    have hA := verified _ _ adj_eq_10_0 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_10_0.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_10_0 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨10, by omega⟩ (1 : Fin 3) = W_10_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 3) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_10_1 = ((1 + s)^23 * (1 + t)^11) * val p q W_10_1 := by
    have hA := verified _ _ adj_eq_10_1 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_10_1.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_10_1 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨10, by omega⟩ (2 : Fin 3) = W_10_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 3) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_10_2 = ((1 + s)^23 * (1 + t)^11) * val p q W_10_2 := by
    have hA := verified _ _ adj_eq_10_2 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_10_2.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_10_2 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_10 := Bi.nonneg wt_10 wt_nn_10 hs0 ht0
  rw [← verified _ _ wt_eq_10 s t] at hwt
  rw [times_apply] at hwt
  have hpad : 0 < val s t padP := by
    have : val s t padP = (1 + s)^2 * (1 + t)^2 := by simp [padP, val, atR]; ring
    rw [this]; exact mul_pos (pow_pos (by linarith only [hs0]) 2) (pow_pos (by linarith only [ht0]) 2)
  have hwt' := nonneg_of_mul_nonneg_right hwt hpad
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn3 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 23) (pow_pos (by linarith only [ht0] : (0 : ℝ) < 1 + t) 11)) hW0 hW1 hW2 hwt'
private lemma row_nn_11 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : t / (1 + t) = q) :
    0 ≤ ∑ k : Fin 3, val p q (Wtab ⟨11, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_three]
  rw [show Wtab ⟨11, by omega⟩ (0 : Fin 3) = W_11_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 3) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_11_0 = ((1 + s)^21 * (1 + t)^10) * val p q W_11_0 := by
    have hA := verified _ _ adj_eq_11_0 s t
    rw [adjOut01_eval 21 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_11_0.all (fun r => decide (r.length ≤ 11)) = true := by decide +kernel
    rw [adjIn01_eval 10 W_11_0 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨11, by omega⟩ (1 : Fin 3) = W_11_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 3) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_11_1 = ((1 + s)^21 * (1 + t)^10) * val p q W_11_1 := by
    have hA := verified _ _ adj_eq_11_1 s t
    rw [adjOut01_eval 21 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_11_1.all (fun r => decide (r.length ≤ 11)) = true := by decide +kernel
    rw [adjIn01_eval 10 W_11_1 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨11, by omega⟩ (2 : Fin 3) = W_11_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 3) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_11_2 = ((1 + s)^21 * (1 + t)^10) * val p q W_11_2 := by
    have hA := verified _ _ adj_eq_11_2 s t
    rw [adjOut01_eval 21 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_11_2.all (fun r => decide (r.length ≤ 11)) = true := by decide +kernel
    rw [adjIn01_eval 10 W_11_2 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_11 := Bi.nonneg wt_11 wt_nn_11 hs0 ht0
  rw [← verified _ _ wt_eq_11 s t] at hwt
  rw [times_apply] at hwt
  have hpad : 0 < val s t padP := by
    have : val s t padP = (1 + s)^2 * (1 + t)^2 := by simp [padP, val, atR]; ring
    rw [this]; exact mul_pos (pow_pos (by linarith only [hs0]) 2) (pow_pos (by linarith only [ht0]) 2)
  have hwt' := nonneg_of_mul_nonneg_right hwt hpad
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn3 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 21) (pow_pos (by linarith only [ht0] : (0 : ℝ) < 1 + t) 10)) hW0 hW1 hW2 hwt'
private lemma row_nn_12 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : t / (1 + t) = q) :
    0 ≤ ∑ k : Fin 3, val p q (Wtab ⟨12, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_three]
  rw [show Wtab ⟨12, by omega⟩ (0 : Fin 3) = W_12_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 3) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_12_0 = ((1 + s)^20 * (1 + t)^10) * val p q W_12_0 := by
    have hA := verified _ _ adj_eq_12_0 s t
    rw [adjOut01_eval 20 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_12_0.all (fun r => decide (r.length ≤ 11)) = true := by decide +kernel
    rw [adjIn01_eval 10 W_12_0 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨12, by omega⟩ (1 : Fin 3) = W_12_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 3) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_12_1 = ((1 + s)^20 * (1 + t)^10) * val p q W_12_1 := by
    have hA := verified _ _ adj_eq_12_1 s t
    rw [adjOut01_eval 20 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_12_1.all (fun r => decide (r.length ≤ 11)) = true := by decide +kernel
    rw [adjIn01_eval 10 W_12_1 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨12, by omega⟩ (2 : Fin 3) = W_12_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 3) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_12_2 = ((1 + s)^20 * (1 + t)^10) * val p q W_12_2 := by
    have hA := verified _ _ adj_eq_12_2 s t
    rw [adjOut01_eval 20 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_12_2.all (fun r => decide (r.length ≤ 11)) = true := by decide +kernel
    rw [adjIn01_eval 10 W_12_2 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_12 := Bi.nonneg wt_12 wt_nn_12 hs0 ht0
  rw [← verified _ _ wt_eq_12 s t] at hwt
  rw [times_apply] at hwt
  have hpad : 0 < val s t padP := by
    have : val s t padP = (1 + s)^2 * (1 + t)^2 := by simp [padP, val, atR]; ring
    rw [this]; exact mul_pos (pow_pos (by linarith only [hs0]) 2) (pow_pos (by linarith only [ht0]) 2)
  have hwt' := nonneg_of_mul_nonneg_right hwt hpad
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn3 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 20) (pow_pos (by linarith only [ht0] : (0 : ℝ) < 1 + t) 10)) hW0 hW1 hW2 hwt'
private lemma row_nn_13 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : t / (1 + t) = q) :
    0 ≤ ∑ k : Fin 3, val p q (Wtab ⟨13, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_three]
  rw [show Wtab ⟨13, by omega⟩ (0 : Fin 3) = W_13_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 3) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_13_0 = ((1 + s)^23 * (1 + t)^11) * val p q W_13_0 := by
    have hA := verified _ _ adj_eq_13_0 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_13_0.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_13_0 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨13, by omega⟩ (1 : Fin 3) = W_13_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 3) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_13_1 = ((1 + s)^23 * (1 + t)^11) * val p q W_13_1 := by
    have hA := verified _ _ adj_eq_13_1 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_13_1.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_13_1 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨13, by omega⟩ (2 : Fin 3) = W_13_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 3) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_13_2 = ((1 + s)^23 * (1 + t)^11) * val p q W_13_2 := by
    have hA := verified _ _ adj_eq_13_2 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_13_2.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_13_2 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_13 := Bi.nonneg wt_13 wt_nn_13 hs0 ht0
  rw [← verified _ _ wt_eq_13 s t] at hwt
  rw [times_apply] at hwt
  have hpad : 0 < val s t padP := by
    have : val s t padP = (1 + s)^2 * (1 + t)^2 := by simp [padP, val, atR]; ring
    rw [this]; exact mul_pos (pow_pos (by linarith only [hs0]) 2) (pow_pos (by linarith only [ht0]) 2)
  have hwt' := nonneg_of_mul_nonneg_right hwt hpad
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn3 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 23) (pow_pos (by linarith only [ht0] : (0 : ℝ) < 1 + t) 11)) hW0 hW1 hW2 hwt'
private lemma row_nn_14 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : t / (1 + t) = q) :
    0 ≤ ∑ k : Fin 3, val p q (Wtab ⟨14, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_three]
  rw [show Wtab ⟨14, by omega⟩ (0 : Fin 3) = W_14_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 3) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_14_0 = ((1 + s)^23 * (1 + t)^11) * val p q W_14_0 := by
    have hA := verified _ _ adj_eq_14_0 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_14_0.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_14_0 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨14, by omega⟩ (1 : Fin 3) = W_14_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 3) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_14_1 = ((1 + s)^23 * (1 + t)^11) * val p q W_14_1 := by
    have hA := verified _ _ adj_eq_14_1 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_14_1.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_14_1 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨14, by omega⟩ (2 : Fin 3) = W_14_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 3) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_14_2 = ((1 + s)^23 * (1 + t)^11) * val p q W_14_2 := by
    have hA := verified _ _ adj_eq_14_2 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_14_2.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_14_2 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_14 := Bi.nonneg wt_14 wt_nn_14 hs0 ht0
  rw [← verified _ _ wt_eq_14 s t] at hwt
  rw [times_apply] at hwt
  have hpad : 0 < val s t padP := by
    have : val s t padP = (1 + s)^2 * (1 + t)^2 := by simp [padP, val, atR]; ring
    rw [this]; exact mul_pos (pow_pos (by linarith only [hs0]) 2) (pow_pos (by linarith only [ht0]) 2)
  have hwt' := nonneg_of_mul_nonneg_right hwt hpad
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn3 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 23) (pow_pos (by linarith only [ht0] : (0 : ℝ) < 1 + t) 11)) hW0 hW1 hW2 hwt'
private lemma row_nn_15 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : t / (1 + t) = q) :
    0 ≤ ∑ k : Fin 3, val p q (Wtab ⟨15, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_three]
  rw [show Wtab ⟨15, by omega⟩ (0 : Fin 3) = W_15_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 3) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_15_0 = ((1 + s)^21 * (1 + t)^11) * val p q W_15_0 := by
    have hA := verified _ _ adj_eq_15_0 s t
    rw [adjOut01_eval 21 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_15_0.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_15_0 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨15, by omega⟩ (1 : Fin 3) = W_15_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 3) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_15_1 = ((1 + s)^21 * (1 + t)^11) * val p q W_15_1 := by
    have hA := verified _ _ adj_eq_15_1 s t
    rw [adjOut01_eval 21 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_15_1.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_15_1 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨15, by omega⟩ (2 : Fin 3) = W_15_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 3) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_15_2 = ((1 + s)^21 * (1 + t)^11) * val p q W_15_2 := by
    have hA := verified _ _ adj_eq_15_2 s t
    rw [adjOut01_eval 21 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_15_2.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_15_2 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_15 := Bi.nonneg wt_15 wt_nn_15 hs0 ht0
  rw [← verified _ _ wt_eq_15 s t] at hwt
  rw [times_apply] at hwt
  have hpad : 0 < val s t padP := by
    have : val s t padP = (1 + s)^2 * (1 + t)^2 := by simp [padP, val, atR]; ring
    rw [this]; exact mul_pos (pow_pos (by linarith only [hs0]) 2) (pow_pos (by linarith only [ht0]) 2)
  have hwt' := nonneg_of_mul_nonneg_right hwt hpad
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn3 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 21) (pow_pos (by linarith only [ht0] : (0 : ℝ) < 1 + t) 11)) hW0 hW1 hW2 hwt'
private lemma row_nn_16 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : t / (1 + t) = q) :
    0 ≤ ∑ k : Fin 3, val p q (Wtab ⟨16, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_three]
  rw [show Wtab ⟨16, by omega⟩ (0 : Fin 3) = W_16_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 3) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_16_0 = ((1 + s)^23 * (1 + t)^11) * val p q W_16_0 := by
    have hA := verified _ _ adj_eq_16_0 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_16_0.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_16_0 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨16, by omega⟩ (1 : Fin 3) = W_16_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 3) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_16_1 = ((1 + s)^23 * (1 + t)^11) * val p q W_16_1 := by
    have hA := verified _ _ adj_eq_16_1 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_16_1.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_16_1 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨16, by omega⟩ (2 : Fin 3) = W_16_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 3) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_16_2 = ((1 + s)^23 * (1 + t)^11) * val p q W_16_2 := by
    have hA := verified _ _ adj_eq_16_2 s t
    rw [adjOut01_eval 23 _ (by simp only [adjIn01, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    have hall : W_16_2.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
    rw [adjIn01_eval 11 W_16_2 (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) _ (by linarith only [ht0] : (1 : ℝ) + t ≠ 0)] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_16 := Bi.nonneg wt_16 wt_nn_16 hs0 ht0
  rw [← verified _ _ wt_eq_16 s t] at hwt
  rw [times_apply] at hwt
  have hpad : 0 < val s t padP := by
    have : val s t padP = (1 + s)^2 * (1 + t)^2 := by simp [padP, val, atR]; ring
    rw [this]; exact mul_pos (pow_pos (by linarith only [hs0]) 2) (pow_pos (by linarith only [ht0]) 2)
  have hwt' := nonneg_of_mul_nonneg_right hwt hpad
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn3 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 23) (pow_pos (by linarith only [ht0] : (0 : ℝ) < 1 + t) 11)) hW0 hW1 hW2 hwt'
theorem covered {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1) :
    Published (Skew.beveled 1 (U_pq p q) (V_pq p q)) 3 := by
  let s := p / (1 - p)
  let t := q / (1 - q)
  have hs : 0 < s := div_pos hp (sub_pos.mpr hp1)
  have ht : 0 < t := div_pos hq (sub_pos.mpr hq1)
  have hs0 : 0 ≤ s := hs.le
  have ht0 : 0 ≤ t := ht.le
  have hpeq : s / (1 + s) = p := by
    have h1 := (sub_pos.mpr hp1).ne'; have h2 : 1 + s ≠ 0 := by linarith only [hs]
    dsimp only [s]; field_simp; ring
  have hqeq : t / (1 + t) = q := by
    have h1 := (sub_pos.mpr hq1).ne'; have h2 : 1 + t ≠ 0 := by linarith only [ht]
    dsimp only [t]; field_simp; ring
  apply J1.published_of_weights hp hq (fun k => val s t (Ftab k)) (by rw [show Ftab (2 : Fin 3) = F_2 from by unfold Ftab; rfl]; exact F_last_pos hs ht)
  intro j; fin_cases j
  · exact row_nn_0 hs0 ht0 hpeq hqeq
  · exact row_nn_1 hs0 ht0 hpeq hqeq
  · exact row_nn_2 hs0 ht0 hpeq hqeq
  · exact row_nn_3 hs0 ht0 hpeq hqeq
  · exact row_nn_4 hs0 ht0 hpeq hqeq
  · exact row_nn_5 hs0 ht0 hpeq hqeq
  · exact row_nn_6 hs0 ht0 hpeq hqeq
  · exact row_nn_7 hs0 ht0 hpeq hqeq
  · exact row_nn_8 hs0 ht0 hpeq hqeq
  · exact row_nn_9 hs0 ht0 hpeq hqeq
  · exact row_nn_10 hs0 ht0 hpeq hqeq
  · exact row_nn_11 hs0 ht0 hpeq hqeq
  · exact row_nn_12 hs0 ht0 hpeq hqeq
  · exact row_nn_13 hs0 ht0 hpeq hqeq
  · exact row_nn_14 hs0 ht0 hpeq hqeq
  · exact row_nn_15 hs0 ht0 hpeq hqeq
  · exact row_nn_16 hs0 ht0 hpeq hqeq
end PentMix.Table.Param.Skew3.Box1
