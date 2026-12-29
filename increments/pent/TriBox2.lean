import TriJ0
import TriBox2C0
import TriBox2C1
import TriBox2C2
import TriBox2C3
import TriBox2C4
import TriBox2C5
import TriBox2C6
import TriBox2C7
import TriBox2C8
noncomputable section
namespace PentMix.Table.Param.Skew3.Box2
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open PentMix.Table.Param.Skew3 PentMix.Table.Param.Skew3.J0 Bi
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
lemma F_last_nn : nn F_3 = true := by decide +kernel
lemma F_last_s_slice : definite (F_3.map (fun r => r.headD 0)) = true := by decide +kernel
lemma val_ge_t0 (P : Poly) (hP : nn P = true) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    atR s (P.map (fun r => r.headD 0)) ≤ val s t P := by
  induction P with
  | nil => simp [val, atR]
  | cons r rs ih =>
    rw [nn, List.all_cons, Bool.and_eq_true] at hP
    rw [List.map_cons, atR, val]
    have hhead : ((r.headD 0 : ℤ) : ℝ) ≤ atR t r := by
      cases r with
      | nil => simp [atR]
      | cons c cs =>
        rw [List.headD_cons, atR]
        rw [good, List.all_cons, Bool.and_eq_true] at hP
        linarith only [mul_nonneg ht (Param.nonneg cs hP.1.2 ht)]
    linarith only [hhead, mul_le_mul_of_nonneg_left (ih hP.2) hs]
lemma F_last_pos {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) : 0 < val s t F_3 :=
  lt_of_lt_of_le (strictly _ F_last_s_slice hs) (val_ge_t0 F_3 F_last_nn hs.le ht)
def Ftab (k : Fin 4) : Poly :=
  match k.val with
  | 0 => F_0
  | 1 => F_1
  | 2 => F_2
  | 3 => F_3
  | _ => []
private lemma row_nn_0 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : 1 + t = q) :
    0 ≤ ∑ k : Fin 4, val p q (Wtab ⟨0, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_four]
  rw [show Wtab ⟨0, by omega⟩ (0 : Fin 4) = W_0_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 4) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_0_0 = ((1 + s)^22 * 1) * val p q W_0_0 := by
    have hA := verified _ _ adj_eq_0_0 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_0_0 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨0, by omega⟩ (1 : Fin 4) = W_0_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 4) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_0_1 = ((1 + s)^22 * 1) * val p q W_0_1 := by
    have hA := verified _ _ adj_eq_0_1 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_0_1 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨0, by omega⟩ (2 : Fin 4) = W_0_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 4) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_0_2 = ((1 + s)^22 * 1) * val p q W_0_2 := by
    have hA := verified _ _ adj_eq_0_2 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_0_2 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨0, by omega⟩ (3 : Fin 4) = W_0_3 from by unfold Wtab; rfl]
  rw [show Ftab (3 : Fin 4) = F_3 from by unfold Ftab; rfl]
  have hW3 : val s t Wb_0_3 = ((1 + s)^22 * 1) * val p q W_0_3 := by
    have hA := verified _ _ adj_eq_0_3 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_0_3 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_0 := Bi.nonneg wt_0 wt_nn_0 hs0 ht0
  rw [← verified _ _ wt_eq_0 s t] at hwt
  have hwt' := hwt
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn4 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 22) (one_pos)) hW0 hW1 hW2 hW3 hwt'
private lemma row_nn_1 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : 1 + t = q) :
    0 ≤ ∑ k : Fin 4, val p q (Wtab ⟨1, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_four]
  rw [show Wtab ⟨1, by omega⟩ (0 : Fin 4) = W_1_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 4) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_1_0 = ((1 + s)^22 * 1) * val p q W_1_0 := by
    have hA := verified _ _ adj_eq_1_0 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_1_0 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨1, by omega⟩ (1 : Fin 4) = W_1_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 4) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_1_1 = ((1 + s)^22 * 1) * val p q W_1_1 := by
    have hA := verified _ _ adj_eq_1_1 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_1_1 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨1, by omega⟩ (2 : Fin 4) = W_1_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 4) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_1_2 = ((1 + s)^22 * 1) * val p q W_1_2 := by
    have hA := verified _ _ adj_eq_1_2 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_1_2 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨1, by omega⟩ (3 : Fin 4) = W_1_3 from by unfold Wtab; rfl]
  rw [show Ftab (3 : Fin 4) = F_3 from by unfold Ftab; rfl]
  have hW3 : val s t Wb_1_3 = ((1 + s)^22 * 1) * val p q W_1_3 := by
    have hA := verified _ _ adj_eq_1_3 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_1_3 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_1 := Bi.nonneg wt_1 wt_nn_1 hs0 ht0
  rw [← verified _ _ wt_eq_1 s t] at hwt
  have hwt' := hwt
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn4 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 22) (one_pos)) hW0 hW1 hW2 hW3 hwt'
private lemma row_nn_2 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : 1 + t = q) :
    0 ≤ ∑ k : Fin 4, val p q (Wtab ⟨2, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_four]
  rw [show Wtab ⟨2, by omega⟩ (0 : Fin 4) = W_2_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 4) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_2_0 = ((1 + s)^12 * 1) * val p q W_2_0 := by
    have hA := verified _ _ adj_eq_2_0 s t
    rw [adjOut01_eval 12 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_2_0 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨2, by omega⟩ (1 : Fin 4) = W_2_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 4) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_2_1 = ((1 + s)^12 * 1) * val p q W_2_1 := by
    have hA := verified _ _ adj_eq_2_1 s t
    rw [adjOut01_eval 12 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_2_1 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨2, by omega⟩ (2 : Fin 4) = W_2_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 4) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_2_2 = ((1 + s)^12 * 1) * val p q W_2_2 := by
    have hA := verified _ _ adj_eq_2_2 s t
    rw [adjOut01_eval 12 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_2_2 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨2, by omega⟩ (3 : Fin 4) = W_2_3 from by unfold Wtab; rfl]
  rw [show Ftab (3 : Fin 4) = F_3 from by unfold Ftab; rfl]
  have hW3 : val s t Wb_2_3 = ((1 + s)^12 * 1) * val p q W_2_3 := by
    have hA := verified _ _ adj_eq_2_3 s t
    rw [adjOut01_eval 12 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_2_3 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_2 := Bi.nonneg wt_2 wt_nn_2 hs0 ht0
  rw [← verified _ _ wt_eq_2 s t] at hwt
  have hwt' := hwt
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn4 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 12) (one_pos)) hW0 hW1 hW2 hW3 hwt'
private lemma row_nn_3 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : 1 + t = q) :
    0 ≤ ∑ k : Fin 4, val p q (Wtab ⟨3, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_four]
  rw [show Wtab ⟨3, by omega⟩ (0 : Fin 4) = W_3_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 4) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_3_0 = ((1 + s)^22 * 1) * val p q W_3_0 := by
    have hA := verified _ _ adj_eq_3_0 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_3_0 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨3, by omega⟩ (1 : Fin 4) = W_3_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 4) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_3_1 = ((1 + s)^22 * 1) * val p q W_3_1 := by
    have hA := verified _ _ adj_eq_3_1 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_3_1 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨3, by omega⟩ (2 : Fin 4) = W_3_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 4) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_3_2 = ((1 + s)^22 * 1) * val p q W_3_2 := by
    have hA := verified _ _ adj_eq_3_2 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_3_2 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨3, by omega⟩ (3 : Fin 4) = W_3_3 from by unfold Wtab; rfl]
  rw [show Ftab (3 : Fin 4) = F_3 from by unfold Ftab; rfl]
  have hW3 : val s t Wb_3_3 = ((1 + s)^22 * 1) * val p q W_3_3 := by
    have hA := verified _ _ adj_eq_3_3 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_3_3 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_3 := Bi.nonneg wt_3 wt_nn_3 hs0 ht0
  rw [← verified _ _ wt_eq_3 s t] at hwt
  have hwt' := hwt
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn4 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 22) (one_pos)) hW0 hW1 hW2 hW3 hwt'
private lemma row_nn_4 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : 1 + t = q) :
    0 ≤ ∑ k : Fin 4, val p q (Wtab ⟨4, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_four]
  rw [show Wtab ⟨4, by omega⟩ (0 : Fin 4) = W_4_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 4) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_4_0 = ((1 + s)^22 * 1) * val p q W_4_0 := by
    have hA := verified _ _ adj_eq_4_0 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_4_0 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨4, by omega⟩ (1 : Fin 4) = W_4_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 4) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_4_1 = ((1 + s)^22 * 1) * val p q W_4_1 := by
    have hA := verified _ _ adj_eq_4_1 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_4_1 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨4, by omega⟩ (2 : Fin 4) = W_4_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 4) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_4_2 = ((1 + s)^22 * 1) * val p q W_4_2 := by
    have hA := verified _ _ adj_eq_4_2 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_4_2 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨4, by omega⟩ (3 : Fin 4) = W_4_3 from by unfold Wtab; rfl]
  rw [show Ftab (3 : Fin 4) = F_3 from by unfold Ftab; rfl]
  have hW3 : val s t Wb_4_3 = ((1 + s)^22 * 1) * val p q W_4_3 := by
    have hA := verified _ _ adj_eq_4_3 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_4_3 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_4 := Bi.nonneg wt_4 wt_nn_4 hs0 ht0
  rw [← verified _ _ wt_eq_4 s t] at hwt
  have hwt' := hwt
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn4 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 22) (one_pos)) hW0 hW1 hW2 hW3 hwt'
private lemma row_nn_5 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : 1 + t = q) :
    0 ≤ ∑ k : Fin 4, val p q (Wtab ⟨5, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_four]
  rw [show Wtab ⟨5, by omega⟩ (0 : Fin 4) = W_5_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 4) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_5_0 = ((1 + s)^15 * 1) * val p q W_5_0 := by
    have hA := verified _ _ adj_eq_5_0 s t
    rw [adjOut01_eval 15 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_5_0 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨5, by omega⟩ (1 : Fin 4) = W_5_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 4) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_5_1 = ((1 + s)^15 * 1) * val p q W_5_1 := by
    have hA := verified _ _ adj_eq_5_1 s t
    rw [adjOut01_eval 15 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_5_1 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨5, by omega⟩ (2 : Fin 4) = W_5_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 4) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_5_2 = ((1 + s)^15 * 1) * val p q W_5_2 := by
    have hA := verified _ _ adj_eq_5_2 s t
    rw [adjOut01_eval 15 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_5_2 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨5, by omega⟩ (3 : Fin 4) = W_5_3 from by unfold Wtab; rfl]
  rw [show Ftab (3 : Fin 4) = F_3 from by unfold Ftab; rfl]
  have hW3 : val s t Wb_5_3 = ((1 + s)^15 * 1) * val p q W_5_3 := by
    have hA := verified _ _ adj_eq_5_3 s t
    rw [adjOut01_eval 15 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_5_3 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_5 := Bi.nonneg wt_5 wt_nn_5 hs0 ht0
  rw [← verified _ _ wt_eq_5 s t] at hwt
  have hwt' := hwt
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn4 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 15) (one_pos)) hW0 hW1 hW2 hW3 hwt'
private lemma row_nn_6 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : 1 + t = q) :
    0 ≤ ∑ k : Fin 4, val p q (Wtab ⟨6, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_four]
  rw [show Wtab ⟨6, by omega⟩ (0 : Fin 4) = W_6_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 4) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_6_0 = ((1 + s)^21 * 1) * val p q W_6_0 := by
    have hA := verified _ _ adj_eq_6_0 s t
    rw [adjOut01_eval 21 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_6_0 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨6, by omega⟩ (1 : Fin 4) = W_6_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 4) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_6_1 = ((1 + s)^21 * 1) * val p q W_6_1 := by
    have hA := verified _ _ adj_eq_6_1 s t
    rw [adjOut01_eval 21 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_6_1 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨6, by omega⟩ (2 : Fin 4) = W_6_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 4) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_6_2 = ((1 + s)^21 * 1) * val p q W_6_2 := by
    have hA := verified _ _ adj_eq_6_2 s t
    rw [adjOut01_eval 21 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_6_2 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨6, by omega⟩ (3 : Fin 4) = W_6_3 from by unfold Wtab; rfl]
  rw [show Ftab (3 : Fin 4) = F_3 from by unfold Ftab; rfl]
  have hW3 : val s t Wb_6_3 = ((1 + s)^21 * 1) * val p q W_6_3 := by
    have hA := verified _ _ adj_eq_6_3 s t
    rw [adjOut01_eval 21 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_6_3 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_6 := Bi.nonneg wt_6 wt_nn_6 hs0 ht0
  rw [← verified _ _ wt_eq_6 s t] at hwt
  have hwt' := hwt
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn4 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 21) (one_pos)) hW0 hW1 hW2 hW3 hwt'
private lemma row_nn_7 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : 1 + t = q) :
    0 ≤ ∑ k : Fin 4, val p q (Wtab ⟨7, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_four]
  rw [show Wtab ⟨7, by omega⟩ (0 : Fin 4) = W_7_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 4) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_7_0 = ((1 + s)^22 * 1) * val p q W_7_0 := by
    have hA := verified _ _ adj_eq_7_0 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_7_0 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨7, by omega⟩ (1 : Fin 4) = W_7_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 4) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_7_1 = ((1 + s)^22 * 1) * val p q W_7_1 := by
    have hA := verified _ _ adj_eq_7_1 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_7_1 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨7, by omega⟩ (2 : Fin 4) = W_7_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 4) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_7_2 = ((1 + s)^22 * 1) * val p q W_7_2 := by
    have hA := verified _ _ adj_eq_7_2 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_7_2 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨7, by omega⟩ (3 : Fin 4) = W_7_3 from by unfold Wtab; rfl]
  rw [show Ftab (3 : Fin 4) = F_3 from by unfold Ftab; rfl]
  have hW3 : val s t Wb_7_3 = ((1 + s)^22 * 1) * val p q W_7_3 := by
    have hA := verified _ _ adj_eq_7_3 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_7_3 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_7 := Bi.nonneg wt_7 wt_nn_7 hs0 ht0
  rw [← verified _ _ wt_eq_7 s t] at hwt
  have hwt' := hwt
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn4 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 22) (one_pos)) hW0 hW1 hW2 hW3 hwt'
private lemma row_nn_8 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : 1 + t = q) :
    0 ≤ ∑ k : Fin 4, val p q (Wtab ⟨8, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_four]
  rw [show Wtab ⟨8, by omega⟩ (0 : Fin 4) = W_8_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 4) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_8_0 = ((1 + s)^16 * 1) * val p q W_8_0 := by
    have hA := verified _ _ adj_eq_8_0 s t
    rw [adjOut01_eval 16 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_8_0 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨8, by omega⟩ (1 : Fin 4) = W_8_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 4) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_8_1 = ((1 + s)^16 * 1) * val p q W_8_1 := by
    have hA := verified _ _ adj_eq_8_1 s t
    rw [adjOut01_eval 16 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_8_1 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨8, by omega⟩ (2 : Fin 4) = W_8_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 4) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_8_2 = ((1 + s)^16 * 1) * val p q W_8_2 := by
    have hA := verified _ _ adj_eq_8_2 s t
    rw [adjOut01_eval 16 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_8_2 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨8, by omega⟩ (3 : Fin 4) = W_8_3 from by unfold Wtab; rfl]
  rw [show Ftab (3 : Fin 4) = F_3 from by unfold Ftab; rfl]
  have hW3 : val s t Wb_8_3 = ((1 + s)^16 * 1) * val p q W_8_3 := by
    have hA := verified _ _ adj_eq_8_3 s t
    rw [adjOut01_eval 16 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_8_3 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_8 := Bi.nonneg wt_8 wt_nn_8 hs0 ht0
  rw [← verified _ _ wt_eq_8 s t] at hwt
  have hwt' := hwt
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn4 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 16) (one_pos)) hW0 hW1 hW2 hW3 hwt'
private lemma row_nn_9 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : 1 + t = q) :
    0 ≤ ∑ k : Fin 4, val p q (Wtab ⟨9, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_four]
  rw [show Wtab ⟨9, by omega⟩ (0 : Fin 4) = W_9_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 4) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_9_0 = ((1 + s)^22 * 1) * val p q W_9_0 := by
    have hA := verified _ _ adj_eq_9_0 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_9_0 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨9, by omega⟩ (1 : Fin 4) = W_9_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 4) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_9_1 = ((1 + s)^22 * 1) * val p q W_9_1 := by
    have hA := verified _ _ adj_eq_9_1 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_9_1 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨9, by omega⟩ (2 : Fin 4) = W_9_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 4) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_9_2 = ((1 + s)^22 * 1) * val p q W_9_2 := by
    have hA := verified _ _ adj_eq_9_2 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_9_2 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨9, by omega⟩ (3 : Fin 4) = W_9_3 from by unfold Wtab; rfl]
  rw [show Ftab (3 : Fin 4) = F_3 from by unfold Ftab; rfl]
  have hW3 : val s t Wb_9_3 = ((1 + s)^22 * 1) * val p q W_9_3 := by
    have hA := verified _ _ adj_eq_9_3 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_9_3 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_9 := Bi.nonneg wt_9 wt_nn_9 hs0 ht0
  rw [← verified _ _ wt_eq_9 s t] at hwt
  have hwt' := hwt
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn4 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 22) (one_pos)) hW0 hW1 hW2 hW3 hwt'
private lemma row_nn_10 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : 1 + t = q) :
    0 ≤ ∑ k : Fin 4, val p q (Wtab ⟨10, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_four]
  rw [show Wtab ⟨10, by omega⟩ (0 : Fin 4) = W_10_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 4) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_10_0 = ((1 + s)^22 * 1) * val p q W_10_0 := by
    have hA := verified _ _ adj_eq_10_0 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_10_0 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨10, by omega⟩ (1 : Fin 4) = W_10_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 4) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_10_1 = ((1 + s)^22 * 1) * val p q W_10_1 := by
    have hA := verified _ _ adj_eq_10_1 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_10_1 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨10, by omega⟩ (2 : Fin 4) = W_10_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 4) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_10_2 = ((1 + s)^22 * 1) * val p q W_10_2 := by
    have hA := verified _ _ adj_eq_10_2 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_10_2 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨10, by omega⟩ (3 : Fin 4) = W_10_3 from by unfold Wtab; rfl]
  rw [show Ftab (3 : Fin 4) = F_3 from by unfold Ftab; rfl]
  have hW3 : val s t Wb_10_3 = ((1 + s)^22 * 1) * val p q W_10_3 := by
    have hA := verified _ _ adj_eq_10_3 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_10_3 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_10 := Bi.nonneg wt_10 wt_nn_10 hs0 ht0
  rw [← verified _ _ wt_eq_10 s t] at hwt
  have hwt' := hwt
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn4 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 22) (one_pos)) hW0 hW1 hW2 hW3 hwt'
private lemma row_nn_11 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : 1 + t = q) :
    0 ≤ ∑ k : Fin 4, val p q (Wtab ⟨11, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_four]
  rw [show Wtab ⟨11, by omega⟩ (0 : Fin 4) = W_11_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 4) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_11_0 = ((1 + s)^19 * 1) * val p q W_11_0 := by
    have hA := verified _ _ adj_eq_11_0 s t
    rw [adjOut01_eval 19 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_11_0 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨11, by omega⟩ (1 : Fin 4) = W_11_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 4) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_11_1 = ((1 + s)^19 * 1) * val p q W_11_1 := by
    have hA := verified _ _ adj_eq_11_1 s t
    rw [adjOut01_eval 19 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_11_1 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨11, by omega⟩ (2 : Fin 4) = W_11_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 4) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_11_2 = ((1 + s)^19 * 1) * val p q W_11_2 := by
    have hA := verified _ _ adj_eq_11_2 s t
    rw [adjOut01_eval 19 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_11_2 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨11, by omega⟩ (3 : Fin 4) = W_11_3 from by unfold Wtab; rfl]
  rw [show Ftab (3 : Fin 4) = F_3 from by unfold Ftab; rfl]
  have hW3 : val s t Wb_11_3 = ((1 + s)^19 * 1) * val p q W_11_3 := by
    have hA := verified _ _ adj_eq_11_3 s t
    rw [adjOut01_eval 19 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_11_3 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_11 := Bi.nonneg wt_11 wt_nn_11 hs0 ht0
  rw [← verified _ _ wt_eq_11 s t] at hwt
  have hwt' := hwt
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn4 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 19) (one_pos)) hW0 hW1 hW2 hW3 hwt'
private lemma row_nn_12 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : 1 + t = q) :
    0 ≤ ∑ k : Fin 4, val p q (Wtab ⟨12, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_four]
  rw [show Wtab ⟨12, by omega⟩ (0 : Fin 4) = W_12_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 4) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_12_0 = ((1 + s)^20 * 1) * val p q W_12_0 := by
    have hA := verified _ _ adj_eq_12_0 s t
    rw [adjOut01_eval 20 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_12_0 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨12, by omega⟩ (1 : Fin 4) = W_12_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 4) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_12_1 = ((1 + s)^20 * 1) * val p q W_12_1 := by
    have hA := verified _ _ adj_eq_12_1 s t
    rw [adjOut01_eval 20 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_12_1 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨12, by omega⟩ (2 : Fin 4) = W_12_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 4) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_12_2 = ((1 + s)^20 * 1) * val p q W_12_2 := by
    have hA := verified _ _ adj_eq_12_2 s t
    rw [adjOut01_eval 20 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_12_2 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨12, by omega⟩ (3 : Fin 4) = W_12_3 from by unfold Wtab; rfl]
  rw [show Ftab (3 : Fin 4) = F_3 from by unfold Ftab; rfl]
  have hW3 : val s t Wb_12_3 = ((1 + s)^20 * 1) * val p q W_12_3 := by
    have hA := verified _ _ adj_eq_12_3 s t
    rw [adjOut01_eval 20 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_12_3 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_12 := Bi.nonneg wt_12 wt_nn_12 hs0 ht0
  rw [← verified _ _ wt_eq_12 s t] at hwt
  have hwt' := hwt
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn4 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 20) (one_pos)) hW0 hW1 hW2 hW3 hwt'
private lemma row_nn_13 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : 1 + t = q) :
    0 ≤ ∑ k : Fin 4, val p q (Wtab ⟨13, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_four]
  rw [show Wtab ⟨13, by omega⟩ (0 : Fin 4) = W_13_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 4) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_13_0 = ((1 + s)^19 * 1) * val p q W_13_0 := by
    have hA := verified _ _ adj_eq_13_0 s t
    rw [adjOut01_eval 19 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_13_0 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨13, by omega⟩ (1 : Fin 4) = W_13_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 4) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_13_1 = ((1 + s)^19 * 1) * val p q W_13_1 := by
    have hA := verified _ _ adj_eq_13_1 s t
    rw [adjOut01_eval 19 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_13_1 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨13, by omega⟩ (2 : Fin 4) = W_13_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 4) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_13_2 = ((1 + s)^19 * 1) * val p q W_13_2 := by
    have hA := verified _ _ adj_eq_13_2 s t
    rw [adjOut01_eval 19 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_13_2 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨13, by omega⟩ (3 : Fin 4) = W_13_3 from by unfold Wtab; rfl]
  rw [show Ftab (3 : Fin 4) = F_3 from by unfold Ftab; rfl]
  have hW3 : val s t Wb_13_3 = ((1 + s)^19 * 1) * val p q W_13_3 := by
    have hA := verified _ _ adj_eq_13_3 s t
    rw [adjOut01_eval 19 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_13_3 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_13 := Bi.nonneg wt_13 wt_nn_13 hs0 ht0
  rw [← verified _ _ wt_eq_13 s t] at hwt
  have hwt' := hwt
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn4 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 19) (one_pos)) hW0 hW1 hW2 hW3 hwt'
private lemma row_nn_14 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : 1 + t = q) :
    0 ≤ ∑ k : Fin 4, val p q (Wtab ⟨14, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_four]
  rw [show Wtab ⟨14, by omega⟩ (0 : Fin 4) = W_14_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 4) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_14_0 = ((1 + s)^21 * 1) * val p q W_14_0 := by
    have hA := verified _ _ adj_eq_14_0 s t
    rw [adjOut01_eval 21 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_14_0 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨14, by omega⟩ (1 : Fin 4) = W_14_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 4) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_14_1 = ((1 + s)^21 * 1) * val p q W_14_1 := by
    have hA := verified _ _ adj_eq_14_1 s t
    rw [adjOut01_eval 21 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_14_1 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨14, by omega⟩ (2 : Fin 4) = W_14_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 4) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_14_2 = ((1 + s)^21 * 1) * val p q W_14_2 := by
    have hA := verified _ _ adj_eq_14_2 s t
    rw [adjOut01_eval 21 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_14_2 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨14, by omega⟩ (3 : Fin 4) = W_14_3 from by unfold Wtab; rfl]
  rw [show Ftab (3 : Fin 4) = F_3 from by unfold Ftab; rfl]
  have hW3 : val s t Wb_14_3 = ((1 + s)^21 * 1) * val p q W_14_3 := by
    have hA := verified _ _ adj_eq_14_3 s t
    rw [adjOut01_eval 21 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_14_3 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_14 := Bi.nonneg wt_14 wt_nn_14 hs0 ht0
  rw [← verified _ _ wt_eq_14 s t] at hwt
  have hwt' := hwt
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn4 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 21) (one_pos)) hW0 hW1 hW2 hW3 hwt'
private lemma row_nn_15 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : 1 + t = q) :
    0 ≤ ∑ k : Fin 4, val p q (Wtab ⟨15, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_four]
  rw [show Wtab ⟨15, by omega⟩ (0 : Fin 4) = W_15_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 4) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_15_0 = ((1 + s)^22 * 1) * val p q W_15_0 := by
    have hA := verified _ _ adj_eq_15_0 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_15_0 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨15, by omega⟩ (1 : Fin 4) = W_15_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 4) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_15_1 = ((1 + s)^22 * 1) * val p q W_15_1 := by
    have hA := verified _ _ adj_eq_15_1 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_15_1 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨15, by omega⟩ (2 : Fin 4) = W_15_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 4) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_15_2 = ((1 + s)^22 * 1) * val p q W_15_2 := by
    have hA := verified _ _ adj_eq_15_2 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_15_2 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨15, by omega⟩ (3 : Fin 4) = W_15_3 from by unfold Wtab; rfl]
  rw [show Ftab (3 : Fin 4) = F_3 from by unfold Ftab; rfl]
  have hW3 : val s t Wb_15_3 = ((1 + s)^22 * 1) * val p q W_15_3 := by
    have hA := verified _ _ adj_eq_15_3 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_15_3 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_15 := Bi.nonneg wt_15 wt_nn_15 hs0 ht0
  rw [← verified _ _ wt_eq_15 s t] at hwt
  have hwt' := hwt
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn4 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 22) (one_pos)) hW0 hW1 hW2 hW3 hwt'
private lemma row_nn_16 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : 1 + t = q) :
    0 ≤ ∑ k : Fin 4, val p q (Wtab ⟨16, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_four]
  rw [show Wtab ⟨16, by omega⟩ (0 : Fin 4) = W_16_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 4) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_16_0 = ((1 + s)^22 * 1) * val p q W_16_0 := by
    have hA := verified _ _ adj_eq_16_0 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_16_0 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨16, by omega⟩ (1 : Fin 4) = W_16_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 4) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_16_1 = ((1 + s)^22 * 1) * val p q W_16_1 := by
    have hA := verified _ _ adj_eq_16_1 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_16_1 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨16, by omega⟩ (2 : Fin 4) = W_16_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 4) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_16_2 = ((1 + s)^22 * 1) * val p q W_16_2 := by
    have hA := verified _ _ adj_eq_16_2 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_16_2 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨16, by omega⟩ (3 : Fin 4) = W_16_3 from by unfold Wtab; rfl]
  rw [show Ftab (3 : Fin 4) = F_3 from by unfold Ftab; rfl]
  have hW3 : val s t Wb_16_3 = ((1 + s)^22 * 1) * val p q W_16_3 := by
    have hA := verified _ _ adj_eq_16_3 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_16_3 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_16 := Bi.nonneg wt_16 wt_nn_16 hs0 ht0
  rw [← verified _ _ wt_eq_16 s t] at hwt
  have hwt' := hwt
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn4 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 22) (one_pos)) hW0 hW1 hW2 hW3 hwt'
private lemma row_nn_17 {p q s t : ℝ} (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hpeq : s / (1 + s) = p) (hqeq : 1 + t = q) :
    0 ≤ ∑ k : Fin 4, val p q (Wtab ⟨17, by omega⟩ k) * val s t (Ftab k) := by
  rw [Fin.sum_univ_four]
  rw [show Wtab ⟨17, by omega⟩ (0 : Fin 4) = W_17_0 from by unfold Wtab; rfl]
  rw [show Ftab (0 : Fin 4) = F_0 from by unfold Ftab; rfl]
  have hW0 : val s t Wb_17_0 = ((1 + s)^22 * 1) * val p q W_17_0 := by
    have hA := verified _ _ adj_eq_17_0 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_17_0 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨17, by omega⟩ (1 : Fin 4) = W_17_1 from by unfold Wtab; rfl]
  rw [show Ftab (1 : Fin 4) = F_1 from by unfold Ftab; rfl]
  have hW1 : val s t Wb_17_1 = ((1 + s)^22 * 1) * val p q W_17_1 := by
    have hA := verified _ _ adj_eq_17_1 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_17_1 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨17, by omega⟩ (2 : Fin 4) = W_17_2 from by unfold Wtab; rfl]
  rw [show Ftab (2 : Fin 4) = F_2 from by unfold Ftab; rfl]
  have hW2 : val s t Wb_17_2 = ((1 + s)^22 * 1) * val p q W_17_2 := by
    have hA := verified _ _ adj_eq_17_2 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_17_2 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  rw [show Wtab ⟨17, by omega⟩ (3 : Fin 4) = W_17_3 from by unfold Wtab; rfl]
  rw [show Ftab (3 : Fin 4) = F_3 from by unfold Ftab; rfl]
  have hW3 : val s t Wb_17_3 = ((1 + s)^22 * 1) * val p q W_17_3 := by
    have hA := verified _ _ adj_eq_17_3 s t
    rw [adjOut01_eval 22 _ (by simp only [adjIn1inf, List.length_map]; decide +kernel) t (by linarith only [hs0] : (1 : ℝ) + s ≠ 0)] at hA
    rw [adjIn1inf_eval W_17_3 _ t] at hA
    rw [hpeq, hqeq] at hA; rw [← hA]; ring
  have hwt : 0 ≤ val s t wt_17 := Bi.nonneg wt_17 wt_nn_17 hs0 ht0
  rw [← verified _ _ wt_eq_17 s t] at hwt
  have hwt' := hwt
  simp only [plus_apply, times_apply] at hwt'
  exact box_nn4 (mul_pos (pow_pos (by linarith only [hs0] : (0 : ℝ) < 1 + s) 22) (one_pos)) hW0 hW1 hW2 hW3 hwt'
theorem covered {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq1 : 1 ≤ q) :
    Published (Skew.beveled 1 (U_pq p q) (V_pq p q)) 3 := by
  have hq : 0 < q := by linarith only [hq1]
  let s := p / (1 - p)
  let t := q - 1
  have hs : 0 < s := div_pos hp (sub_pos.mpr hp1)
  have ht : 0 ≤ t := sub_nonneg.mpr hq1
  have hs0 : 0 ≤ s := hs.le
  have ht0 : 0 ≤ t := ht
  have hpeq : s / (1 + s) = p := by
    have h1 := (sub_pos.mpr hp1).ne'; have h2 : 1 + s ≠ 0 := by linarith only [hs]
    dsimp only [s]; field_simp; ring
  have hqeq : 1 + t = q := by dsimp only [t]; ring
  apply J0.published_of_weights hp hq (fun k => val s t (Ftab k)) (by rw [show Ftab (3 : Fin 4) = F_3 from by unfold Ftab; rfl]; exact F_last_pos hs ht)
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
  · exact row_nn_17 hs0 ht0 hpeq hqeq
end PentMix.Table.Param.Skew3.Box2
