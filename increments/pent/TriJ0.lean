import TriJ0C0
import TriJ0C1
import TriJ0C2
import TriJ0C3
import TriJ0C4
import TriJ0C5
import TriJ0C6
import TriJ0C7
import TriJ0C8
import TriJ0C9
import TriJ0C10
import TriJ0C11
import TriJ0C12
import TriJ0C13
import TriJ0C14
import TriJ0C15
import TriJ0C16
import TriJ0C17
import TriJ0Bal
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Skew3.J0
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open PentMix.Table.Param.Skew3 Normalize Bi

def Ttab (j : Fin 18) (k : Fin 4) : Poly :=
  match j.val, k.val with
  | 0, 0 => T_0_0
  | 0, 1 => T_0_1
  | 0, 2 => T_0_2
  | 0, 3 => T_0_3
  | 1, 0 => T_1_0
  | 1, 1 => T_1_1
  | 1, 2 => T_1_2
  | 1, 3 => T_1_3
  | 2, 0 => T_2_0
  | 2, 1 => T_2_1
  | 2, 2 => T_2_2
  | 2, 3 => T_2_3
  | 3, 0 => T_3_0
  | 3, 1 => T_3_1
  | 3, 2 => T_3_2
  | 3, 3 => T_3_3
  | 4, 0 => T_4_0
  | 4, 1 => T_4_1
  | 4, 2 => T_4_2
  | 4, 3 => T_4_3
  | 5, 0 => T_5_0
  | 5, 1 => T_5_1
  | 5, 2 => T_5_2
  | 5, 3 => T_5_3
  | 6, 0 => T_6_0
  | 6, 1 => T_6_1
  | 6, 2 => T_6_2
  | 6, 3 => T_6_3
  | 7, 0 => T_7_0
  | 7, 1 => T_7_1
  | 7, 2 => T_7_2
  | 7, 3 => T_7_3
  | 8, 0 => T_8_0
  | 8, 1 => T_8_1
  | 8, 2 => T_8_2
  | 8, 3 => T_8_3
  | 9, 0 => T_9_0
  | 9, 1 => T_9_1
  | 9, 2 => T_9_2
  | 9, 3 => T_9_3
  | 10, 0 => T_10_0
  | 10, 1 => T_10_1
  | 10, 2 => T_10_2
  | 10, 3 => T_10_3
  | 11, 0 => T_11_0
  | 11, 1 => T_11_1
  | 11, 2 => T_11_2
  | 11, 3 => T_11_3
  | 12, 0 => T_12_0
  | 12, 1 => T_12_1
  | 12, 2 => T_12_2
  | 12, 3 => T_12_3
  | 13, 0 => T_13_0
  | 13, 1 => T_13_1
  | 13, 2 => T_13_2
  | 13, 3 => T_13_3
  | 14, 0 => T_14_0
  | 14, 1 => T_14_1
  | 14, 2 => T_14_2
  | 14, 3 => T_14_3
  | 15, 0 => T_15_0
  | 15, 1 => T_15_1
  | 15, 2 => T_15_2
  | 15, 3 => T_15_3
  | 16, 0 => T_16_0
  | 16, 1 => T_16_1
  | 16, 2 => T_16_2
  | 16, 3 => T_16_3
  | 17, 0 => T_17_0
  | 17, 1 => T_17_1
  | 17, 2 => T_17_2
  | 17, 3 => T_17_3
  | _, _ => []
def Ctab (ti : Fin 24) (k : Fin 4) : Poly :=
  match ti.val, k.val with
  | 0, 0 => C_0_0
  | 0, 1 => C_0_1
  | 0, 2 => C_0_2
  | 0, 3 => C_0_3
  | 1, 0 => C_1_0
  | 1, 1 => C_1_1
  | 1, 2 => C_1_2
  | 1, 3 => C_1_3
  | 2, 0 => C_2_0
  | 2, 1 => C_2_1
  | 2, 2 => C_2_2
  | 2, 3 => C_2_3
  | 3, 0 => C_3_0
  | 3, 1 => C_3_1
  | 3, 2 => C_3_2
  | 3, 3 => C_3_3
  | 4, 0 => C_4_0
  | 4, 1 => C_4_1
  | 4, 2 => C_4_2
  | 4, 3 => C_4_3
  | 5, 0 => C_5_0
  | 5, 1 => C_5_1
  | 5, 2 => C_5_2
  | 5, 3 => C_5_3
  | 6, 0 => C_6_0
  | 6, 1 => C_6_1
  | 6, 2 => C_6_2
  | 6, 3 => C_6_3
  | 7, 0 => C_7_0
  | 7, 1 => C_7_1
  | 7, 2 => C_7_2
  | 7, 3 => C_7_3
  | 8, 0 => C_8_0
  | 8, 1 => C_8_1
  | 8, 2 => C_8_2
  | 8, 3 => C_8_3
  | 9, 0 => C_9_0
  | 9, 1 => C_9_1
  | 9, 2 => C_9_2
  | 9, 3 => C_9_3
  | 10, 0 => C_10_0
  | 10, 1 => C_10_1
  | 10, 2 => C_10_2
  | 10, 3 => C_10_3
  | 11, 0 => C_11_0
  | 11, 1 => C_11_1
  | 11, 2 => C_11_2
  | 11, 3 => C_11_3
  | 12, 0 => C_12_0
  | 12, 1 => C_12_1
  | 12, 2 => C_12_2
  | 12, 3 => C_12_3
  | 13, 0 => C_13_0
  | 13, 1 => C_13_1
  | 13, 2 => C_13_2
  | 13, 3 => C_13_3
  | 14, 0 => C_14_0
  | 14, 1 => C_14_1
  | 14, 2 => C_14_2
  | 14, 3 => C_14_3
  | 15, 0 => C_15_0
  | 15, 1 => C_15_1
  | 15, 2 => C_15_2
  | 15, 3 => C_15_3
  | 16, 0 => C_16_0
  | 16, 1 => C_16_1
  | 16, 2 => C_16_2
  | 16, 3 => C_16_3
  | 17, 0 => C_17_0
  | 17, 1 => C_17_1
  | 17, 2 => C_17_2
  | 17, 3 => C_17_3
  | 18, 0 => C_18_0
  | 18, 1 => C_18_1
  | 18, 2 => C_18_2
  | 18, 3 => C_18_3
  | 19, 0 => C_19_0
  | 19, 1 => C_19_1
  | 19, 2 => C_19_2
  | 19, 3 => C_19_3
  | 20, 0 => C_20_0
  | 20, 1 => C_20_1
  | 20, 2 => C_20_2
  | 20, 3 => C_20_3
  | 21, 0 => C_21_0
  | 21, 1 => C_21_1
  | 21, 2 => C_21_2
  | 21, 3 => C_21_3
  | 22, 0 => C_22_0
  | 22, 1 => C_22_1
  | 22, 2 => C_22_2
  | 22, 3 => C_22_3
  | 23, 0 => C_23_0
  | 23, 1 => C_23_1
  | 23, 2 => C_23_2
  | 23, 3 => C_23_3
  | _, _ => []
def Tval (u v : ℝ) (f : Fin 4 → ℝ) (j : Fin 18) : ℝ :=
  ∑ k : Fin 4, val u v (Ttab j k) * f k
private lemma scale_sum_nn3 {t0 t1 t2 w0 w1 w2 f0 f1 f2 pf d1 d2 : ℝ}
    (hpf : 0 ≤ pf) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (e0 : t0 * d1 * d2 = pf * w0) (e1 : t1 * d1 * d2 = pf * w1) (e2 : t2 * d1 * d2 = pf * w2)
    (hw : 0 ≤ w0 * f0 + w1 * f1 + w2 * f2) : 0 ≤ t0 * f0 + t1 * f1 + t2 * f2 := by
  have he : (t0 * f0 + t1 * f1 + t2 * f2) * (d1 * d2) = pf * (w0 * f0 + w1 * f1 + w2 * f2) := by
    linear_combination f0 * e0 + f1 * e1 + f2 * e2
  have hnn := mul_nonneg hpf hw; rw [← he] at hnn
  exact nonneg_of_mul_nonneg_left hnn (mul_pos hd1 hd2)
private lemma scale_sum_nn4 {t0 t1 t2 t3 w0 w1 w2 w3 f0 f1 f2 f3 pf d1 d2 : ℝ}
    (hpf : 0 ≤ pf) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (e0 : t0 * d1 * d2 = pf * w0) (e1 : t1 * d1 * d2 = pf * w1)
    (e2 : t2 * d1 * d2 = pf * w2) (e3 : t3 * d1 * d2 = pf * w3)
    (hw : 0 ≤ w0 * f0 + w1 * f1 + w2 * f2 + w3 * f3) :
    0 ≤ t0 * f0 + t1 * f1 + t2 * f2 + t3 * f3 := by
  have he : (t0 * f0 + t1 * f1 + t2 * f2 + t3 * f3) * (d1 * d2) = pf * (w0 * f0 + w1 * f1 + w2 * f2 + w3 * f3) := by
    linear_combination f0 * e0 + f1 * e1 + f2 * e2 + f3 * e3
  have hnn := mul_nonneg hpf hw; rw [← he] at hnn
  exact nonneg_of_mul_nonneg_left hnn (mul_pos hd1 hd2)
private lemma row_lc3 {c0 c1 c2 r0 r1 r2 f0 f1 f2 d : ℝ}
    (e0 : c0 * d = r0) (e1 : c1 * d = r1) (e2 : c2 * d = r2) :
    r0 * f0 + r1 * f1 + r2 * f2 = (c0 * f0 + c1 * f1 + c2 * f2) * d := by
  linear_combination -(f0 * e0 + f1 * e1 + f2 * e2)
private lemma row_lc4 {c0 c1 c2 c3 r0 r1 r2 r3 f0 f1 f2 f3 d : ℝ}
    (e0 : c0 * d = r0) (e1 : c1 * d = r1) (e2 : c2 * d = r2) (e3 : c3 * d = r3) :
    r0 * f0 + r1 * f1 + r2 * f2 + r3 * f3 = (c0 * f0 + c1 * f1 + c2 * f2 + c3 * f3) * d := by
  linear_combination -(f0 * e0 + f1 * e1 + f2 * e2 + f3 * e3)
lemma raw_wt_nonneg {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (f : Fin 4 → ℝ) (j : Fin 18) (hw : 0 ≤ ∑ k : Fin 4, val p q (Wtab j k) * f k) :
    0 ≤ Tval (U_pq p q) (V_pq p q) f j := by
  obtain ⟨hu, hu1, hv, hvu, hband⟩ := param_bounds hp hq
  have h1 := uDen_pos hp
  have h2 := vDen_pos hp hq
  unfold Tval
  fin_cases j
  · have hpf := pf_pos_0 hu hu1 hband hvu
    rw [Fin.sum_univ_four] at hw ⊢
    dsimp only at hw ⊢
    rw [show Wtab ⟨0, by omega⟩ (0 : Fin 4) = W_0_0 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨0, by omega⟩ (0 : Fin 4) = T_0_0 from by unfold Ttab; rfl]
    rw [show Wtab ⟨0, by omega⟩ (1 : Fin 4) = W_0_1 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨0, by omega⟩ (1 : Fin 4) = T_0_1 from by unfold Ttab; rfl]
    rw [show Wtab ⟨0, by omega⟩ (2 : Fin 4) = W_0_2 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨0, by omega⟩ (2 : Fin 4) = T_0_2 from by unfold Ttab; rfl]
    rw [show Wtab ⟨0, by omega⟩ (3 : Fin 4) = W_0_3 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨0, by omega⟩ (3 : Fin 4) = T_0_3 from by unfold Ttab; rfl]
    exact scale_sum_nn4 hpf.le (pow_pos h1 11) (pow_pos h2 11) (W_eval_0_0 hp hq) (W_eval_0_1 hp hq) (W_eval_0_2 hp hq) (W_eval_0_3 hp hq) hw
  · have hpf := pf_pos_1 hu hu1 hband hvu
    rw [Fin.sum_univ_four] at hw ⊢
    dsimp only at hw ⊢
    rw [show Wtab ⟨1, by omega⟩ (0 : Fin 4) = W_1_0 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨1, by omega⟩ (0 : Fin 4) = T_1_0 from by unfold Ttab; rfl]
    rw [show Wtab ⟨1, by omega⟩ (1 : Fin 4) = W_1_1 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨1, by omega⟩ (1 : Fin 4) = T_1_1 from by unfold Ttab; rfl]
    rw [show Wtab ⟨1, by omega⟩ (2 : Fin 4) = W_1_2 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨1, by omega⟩ (2 : Fin 4) = T_1_2 from by unfold Ttab; rfl]
    rw [show Wtab ⟨1, by omega⟩ (3 : Fin 4) = W_1_3 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨1, by omega⟩ (3 : Fin 4) = T_1_3 from by unfold Ttab; rfl]
    exact scale_sum_nn4 hpf.le (pow_pos h1 11) (pow_pos h2 11) (W_eval_1_0 hp hq) (W_eval_1_1 hp hq) (W_eval_1_2 hp hq) (W_eval_1_3 hp hq) hw
  · have hpf := pf_pos_2 hu hu1 hband hvu
    rw [Fin.sum_univ_four] at hw ⊢
    dsimp only at hw ⊢
    rw [show Wtab ⟨2, by omega⟩ (0 : Fin 4) = W_2_0 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨2, by omega⟩ (0 : Fin 4) = T_2_0 from by unfold Ttab; rfl]
    rw [show Wtab ⟨2, by omega⟩ (1 : Fin 4) = W_2_1 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨2, by omega⟩ (1 : Fin 4) = T_2_1 from by unfold Ttab; rfl]
    rw [show Wtab ⟨2, by omega⟩ (2 : Fin 4) = W_2_2 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨2, by omega⟩ (2 : Fin 4) = T_2_2 from by unfold Ttab; rfl]
    rw [show Wtab ⟨2, by omega⟩ (3 : Fin 4) = W_2_3 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨2, by omega⟩ (3 : Fin 4) = T_2_3 from by unfold Ttab; rfl]
    exact scale_sum_nn4 hpf.le (pow_pos h1 6) (pow_pos h2 6) (W_eval_2_0 hp hq) (W_eval_2_1 hp hq) (W_eval_2_2 hp hq) (W_eval_2_3 hp hq) hw
  · have hpf := pf_pos_3 hu hu1 hband hvu
    rw [Fin.sum_univ_four] at hw ⊢
    dsimp only at hw ⊢
    rw [show Wtab ⟨3, by omega⟩ (0 : Fin 4) = W_3_0 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨3, by omega⟩ (0 : Fin 4) = T_3_0 from by unfold Ttab; rfl]
    rw [show Wtab ⟨3, by omega⟩ (1 : Fin 4) = W_3_1 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨3, by omega⟩ (1 : Fin 4) = T_3_1 from by unfold Ttab; rfl]
    rw [show Wtab ⟨3, by omega⟩ (2 : Fin 4) = W_3_2 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨3, by omega⟩ (2 : Fin 4) = T_3_2 from by unfold Ttab; rfl]
    rw [show Wtab ⟨3, by omega⟩ (3 : Fin 4) = W_3_3 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨3, by omega⟩ (3 : Fin 4) = T_3_3 from by unfold Ttab; rfl]
    exact scale_sum_nn4 hpf.le (pow_pos h1 11) (pow_pos h2 11) (W_eval_3_0 hp hq) (W_eval_3_1 hp hq) (W_eval_3_2 hp hq) (W_eval_3_3 hp hq) hw
  · have hpf := pf_pos_4 hu hu1 hband hvu
    rw [Fin.sum_univ_four] at hw ⊢
    dsimp only at hw ⊢
    rw [show Wtab ⟨4, by omega⟩ (0 : Fin 4) = W_4_0 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨4, by omega⟩ (0 : Fin 4) = T_4_0 from by unfold Ttab; rfl]
    rw [show Wtab ⟨4, by omega⟩ (1 : Fin 4) = W_4_1 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨4, by omega⟩ (1 : Fin 4) = T_4_1 from by unfold Ttab; rfl]
    rw [show Wtab ⟨4, by omega⟩ (2 : Fin 4) = W_4_2 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨4, by omega⟩ (2 : Fin 4) = T_4_2 from by unfold Ttab; rfl]
    rw [show Wtab ⟨4, by omega⟩ (3 : Fin 4) = W_4_3 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨4, by omega⟩ (3 : Fin 4) = T_4_3 from by unfold Ttab; rfl]
    exact scale_sum_nn4 hpf.le (pow_pos h1 11) (pow_pos h2 11) (W_eval_4_0 hp hq) (W_eval_4_1 hp hq) (W_eval_4_2 hp hq) (W_eval_4_3 hp hq) hw
  · have hpf := pf_pos_5 hu hu1 hband hvu
    rw [Fin.sum_univ_four] at hw ⊢
    dsimp only at hw ⊢
    rw [show Wtab ⟨5, by omega⟩ (0 : Fin 4) = W_5_0 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨5, by omega⟩ (0 : Fin 4) = T_5_0 from by unfold Ttab; rfl]
    rw [show Wtab ⟨5, by omega⟩ (1 : Fin 4) = W_5_1 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨5, by omega⟩ (1 : Fin 4) = T_5_1 from by unfold Ttab; rfl]
    rw [show Wtab ⟨5, by omega⟩ (2 : Fin 4) = W_5_2 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨5, by omega⟩ (2 : Fin 4) = T_5_2 from by unfold Ttab; rfl]
    rw [show Wtab ⟨5, by omega⟩ (3 : Fin 4) = W_5_3 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨5, by omega⟩ (3 : Fin 4) = T_5_3 from by unfold Ttab; rfl]
    exact scale_sum_nn4 hpf.le (pow_pos h1 7) (pow_pos h2 8) (W_eval_5_0 hp hq) (W_eval_5_1 hp hq) (W_eval_5_2 hp hq) (W_eval_5_3 hp hq) hw
  · have hpf := pf_pos_6 hu hu1 hband hvu
    rw [Fin.sum_univ_four] at hw ⊢
    dsimp only at hw ⊢
    rw [show Wtab ⟨6, by omega⟩ (0 : Fin 4) = W_6_0 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨6, by omega⟩ (0 : Fin 4) = T_6_0 from by unfold Ttab; rfl]
    rw [show Wtab ⟨6, by omega⟩ (1 : Fin 4) = W_6_1 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨6, by omega⟩ (1 : Fin 4) = T_6_1 from by unfold Ttab; rfl]
    rw [show Wtab ⟨6, by omega⟩ (2 : Fin 4) = W_6_2 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨6, by omega⟩ (2 : Fin 4) = T_6_2 from by unfold Ttab; rfl]
    rw [show Wtab ⟨6, by omega⟩ (3 : Fin 4) = W_6_3 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨6, by omega⟩ (3 : Fin 4) = T_6_3 from by unfold Ttab; rfl]
    exact scale_sum_nn4 hpf.le (pow_pos h1 11) (pow_pos h2 10) (W_eval_6_0 hp hq) (W_eval_6_1 hp hq) (W_eval_6_2 hp hq) (W_eval_6_3 hp hq) hw
  · have hpf := pf_pos_7 hu hu1 hband hvu
    rw [Fin.sum_univ_four] at hw ⊢
    dsimp only at hw ⊢
    rw [show Wtab ⟨7, by omega⟩ (0 : Fin 4) = W_7_0 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨7, by omega⟩ (0 : Fin 4) = T_7_0 from by unfold Ttab; rfl]
    rw [show Wtab ⟨7, by omega⟩ (1 : Fin 4) = W_7_1 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨7, by omega⟩ (1 : Fin 4) = T_7_1 from by unfold Ttab; rfl]
    rw [show Wtab ⟨7, by omega⟩ (2 : Fin 4) = W_7_2 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨7, by omega⟩ (2 : Fin 4) = T_7_2 from by unfold Ttab; rfl]
    rw [show Wtab ⟨7, by omega⟩ (3 : Fin 4) = W_7_3 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨7, by omega⟩ (3 : Fin 4) = T_7_3 from by unfold Ttab; rfl]
    exact scale_sum_nn4 hpf.le (pow_pos h1 11) (pow_pos h2 11) (W_eval_7_0 hp hq) (W_eval_7_1 hp hq) (W_eval_7_2 hp hq) (W_eval_7_3 hp hq) hw
  · have hpf := pf_pos_8 hu hu1 hband hvu
    rw [Fin.sum_univ_four] at hw ⊢
    dsimp only at hw ⊢
    rw [show Wtab ⟨8, by omega⟩ (0 : Fin 4) = W_8_0 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨8, by omega⟩ (0 : Fin 4) = T_8_0 from by unfold Ttab; rfl]
    rw [show Wtab ⟨8, by omega⟩ (1 : Fin 4) = W_8_1 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨8, by omega⟩ (1 : Fin 4) = T_8_1 from by unfold Ttab; rfl]
    rw [show Wtab ⟨8, by omega⟩ (2 : Fin 4) = W_8_2 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨8, by omega⟩ (2 : Fin 4) = T_8_2 from by unfold Ttab; rfl]
    rw [show Wtab ⟨8, by omega⟩ (3 : Fin 4) = W_8_3 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨8, by omega⟩ (3 : Fin 4) = T_8_3 from by unfold Ttab; rfl]
    exact scale_sum_nn4 hpf.le (pow_pos h1 8) (pow_pos h2 8) (W_eval_8_0 hp hq) (W_eval_8_1 hp hq) (W_eval_8_2 hp hq) (W_eval_8_3 hp hq) hw
  · have hpf := pf_pos_9 hu hu1 hband hvu
    rw [Fin.sum_univ_four] at hw ⊢
    dsimp only at hw ⊢
    rw [show Wtab ⟨9, by omega⟩ (0 : Fin 4) = W_9_0 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨9, by omega⟩ (0 : Fin 4) = T_9_0 from by unfold Ttab; rfl]
    rw [show Wtab ⟨9, by omega⟩ (1 : Fin 4) = W_9_1 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨9, by omega⟩ (1 : Fin 4) = T_9_1 from by unfold Ttab; rfl]
    rw [show Wtab ⟨9, by omega⟩ (2 : Fin 4) = W_9_2 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨9, by omega⟩ (2 : Fin 4) = T_9_2 from by unfold Ttab; rfl]
    rw [show Wtab ⟨9, by omega⟩ (3 : Fin 4) = W_9_3 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨9, by omega⟩ (3 : Fin 4) = T_9_3 from by unfold Ttab; rfl]
    exact scale_sum_nn4 hpf.le (pow_pos h1 11) (pow_pos h2 11) (W_eval_9_0 hp hq) (W_eval_9_1 hp hq) (W_eval_9_2 hp hq) (W_eval_9_3 hp hq) hw
  · have hpf := pf_pos_10 hu hu1 hband hvu
    rw [Fin.sum_univ_four] at hw ⊢
    dsimp only at hw ⊢
    rw [show Wtab ⟨10, by omega⟩ (0 : Fin 4) = W_10_0 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨10, by omega⟩ (0 : Fin 4) = T_10_0 from by unfold Ttab; rfl]
    rw [show Wtab ⟨10, by omega⟩ (1 : Fin 4) = W_10_1 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨10, by omega⟩ (1 : Fin 4) = T_10_1 from by unfold Ttab; rfl]
    rw [show Wtab ⟨10, by omega⟩ (2 : Fin 4) = W_10_2 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨10, by omega⟩ (2 : Fin 4) = T_10_2 from by unfold Ttab; rfl]
    rw [show Wtab ⟨10, by omega⟩ (3 : Fin 4) = W_10_3 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨10, by omega⟩ (3 : Fin 4) = T_10_3 from by unfold Ttab; rfl]
    exact scale_sum_nn4 hpf.le (pow_pos h1 11) (pow_pos h2 11) (W_eval_10_0 hp hq) (W_eval_10_1 hp hq) (W_eval_10_2 hp hq) (W_eval_10_3 hp hq) hw
  · have hpf := pf_pos_11 hu hu1 hband hvu
    rw [Fin.sum_univ_four] at hw ⊢
    dsimp only at hw ⊢
    rw [show Wtab ⟨11, by omega⟩ (0 : Fin 4) = W_11_0 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨11, by omega⟩ (0 : Fin 4) = T_11_0 from by unfold Ttab; rfl]
    rw [show Wtab ⟨11, by omega⟩ (1 : Fin 4) = W_11_1 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨11, by omega⟩ (1 : Fin 4) = T_11_1 from by unfold Ttab; rfl]
    rw [show Wtab ⟨11, by omega⟩ (2 : Fin 4) = W_11_2 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨11, by omega⟩ (2 : Fin 4) = T_11_2 from by unfold Ttab; rfl]
    rw [show Wtab ⟨11, by omega⟩ (3 : Fin 4) = W_11_3 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨11, by omega⟩ (3 : Fin 4) = T_11_3 from by unfold Ttab; rfl]
    exact scale_sum_nn4 hpf.le (pow_pos h1 9) (pow_pos h2 10) (W_eval_11_0 hp hq) (W_eval_11_1 hp hq) (W_eval_11_2 hp hq) (W_eval_11_3 hp hq) hw
  · have hpf := pf_pos_12 hu hu1 hband hvu
    rw [Fin.sum_univ_four] at hw ⊢
    dsimp only at hw ⊢
    rw [show Wtab ⟨12, by omega⟩ (0 : Fin 4) = W_12_0 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨12, by omega⟩ (0 : Fin 4) = T_12_0 from by unfold Ttab; rfl]
    rw [show Wtab ⟨12, by omega⟩ (1 : Fin 4) = W_12_1 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨12, by omega⟩ (1 : Fin 4) = T_12_1 from by unfold Ttab; rfl]
    rw [show Wtab ⟨12, by omega⟩ (2 : Fin 4) = W_12_2 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨12, by omega⟩ (2 : Fin 4) = T_12_2 from by unfold Ttab; rfl]
    rw [show Wtab ⟨12, by omega⟩ (3 : Fin 4) = W_12_3 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨12, by omega⟩ (3 : Fin 4) = T_12_3 from by unfold Ttab; rfl]
    exact scale_sum_nn4 hpf.le (pow_pos h1 10) (pow_pos h2 10) (W_eval_12_0 hp hq) (W_eval_12_1 hp hq) (W_eval_12_2 hp hq) (W_eval_12_3 hp hq) hw
  · have hpf := pf_pos_13 hu hu1 hband hvu
    rw [Fin.sum_univ_four] at hw ⊢
    dsimp only at hw ⊢
    rw [show Wtab ⟨13, by omega⟩ (0 : Fin 4) = W_13_0 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨13, by omega⟩ (0 : Fin 4) = T_13_0 from by unfold Ttab; rfl]
    rw [show Wtab ⟨13, by omega⟩ (1 : Fin 4) = W_13_1 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨13, by omega⟩ (1 : Fin 4) = T_13_1 from by unfold Ttab; rfl]
    rw [show Wtab ⟨13, by omega⟩ (2 : Fin 4) = W_13_2 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨13, by omega⟩ (2 : Fin 4) = T_13_2 from by unfold Ttab; rfl]
    rw [show Wtab ⟨13, by omega⟩ (3 : Fin 4) = W_13_3 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨13, by omega⟩ (3 : Fin 4) = T_13_3 from by unfold Ttab; rfl]
    exact scale_sum_nn4 hpf.le (pow_pos h1 9) (pow_pos h2 10) (W_eval_13_0 hp hq) (W_eval_13_1 hp hq) (W_eval_13_2 hp hq) (W_eval_13_3 hp hq) hw
  · have hpf := pf_pos_14 hu hu1 hband hvu
    rw [Fin.sum_univ_four] at hw ⊢
    dsimp only at hw ⊢
    rw [show Wtab ⟨14, by omega⟩ (0 : Fin 4) = W_14_0 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨14, by omega⟩ (0 : Fin 4) = T_14_0 from by unfold Ttab; rfl]
    rw [show Wtab ⟨14, by omega⟩ (1 : Fin 4) = W_14_1 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨14, by omega⟩ (1 : Fin 4) = T_14_1 from by unfold Ttab; rfl]
    rw [show Wtab ⟨14, by omega⟩ (2 : Fin 4) = W_14_2 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨14, by omega⟩ (2 : Fin 4) = T_14_2 from by unfold Ttab; rfl]
    rw [show Wtab ⟨14, by omega⟩ (3 : Fin 4) = W_14_3 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨14, by omega⟩ (3 : Fin 4) = T_14_3 from by unfold Ttab; rfl]
    exact scale_sum_nn4 hpf.le (pow_pos h1 11) (pow_pos h2 10) (W_eval_14_0 hp hq) (W_eval_14_1 hp hq) (W_eval_14_2 hp hq) (W_eval_14_3 hp hq) hw
  · have hpf := pf_pos_15 hu hu1 hband hvu
    rw [Fin.sum_univ_four] at hw ⊢
    dsimp only at hw ⊢
    rw [show Wtab ⟨15, by omega⟩ (0 : Fin 4) = W_15_0 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨15, by omega⟩ (0 : Fin 4) = T_15_0 from by unfold Ttab; rfl]
    rw [show Wtab ⟨15, by omega⟩ (1 : Fin 4) = W_15_1 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨15, by omega⟩ (1 : Fin 4) = T_15_1 from by unfold Ttab; rfl]
    rw [show Wtab ⟨15, by omega⟩ (2 : Fin 4) = W_15_2 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨15, by omega⟩ (2 : Fin 4) = T_15_2 from by unfold Ttab; rfl]
    rw [show Wtab ⟨15, by omega⟩ (3 : Fin 4) = W_15_3 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨15, by omega⟩ (3 : Fin 4) = T_15_3 from by unfold Ttab; rfl]
    exact scale_sum_nn4 hpf.le (pow_pos h1 11) (pow_pos h2 11) (W_eval_15_0 hp hq) (W_eval_15_1 hp hq) (W_eval_15_2 hp hq) (W_eval_15_3 hp hq) hw
  · have hpf := pf_pos_16 hu hu1 hband hvu
    rw [Fin.sum_univ_four] at hw ⊢
    dsimp only at hw ⊢
    rw [show Wtab ⟨16, by omega⟩ (0 : Fin 4) = W_16_0 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨16, by omega⟩ (0 : Fin 4) = T_16_0 from by unfold Ttab; rfl]
    rw [show Wtab ⟨16, by omega⟩ (1 : Fin 4) = W_16_1 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨16, by omega⟩ (1 : Fin 4) = T_16_1 from by unfold Ttab; rfl]
    rw [show Wtab ⟨16, by omega⟩ (2 : Fin 4) = W_16_2 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨16, by omega⟩ (2 : Fin 4) = T_16_2 from by unfold Ttab; rfl]
    rw [show Wtab ⟨16, by omega⟩ (3 : Fin 4) = W_16_3 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨16, by omega⟩ (3 : Fin 4) = T_16_3 from by unfold Ttab; rfl]
    exact scale_sum_nn4 hpf.le (pow_pos h1 11) (pow_pos h2 11) (W_eval_16_0 hp hq) (W_eval_16_1 hp hq) (W_eval_16_2 hp hq) (W_eval_16_3 hp hq) hw
  · have hpf := pf_pos_17 hu hu1 hband hvu
    rw [Fin.sum_univ_four] at hw ⊢
    dsimp only at hw ⊢
    rw [show Wtab ⟨17, by omega⟩ (0 : Fin 4) = W_17_0 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨17, by omega⟩ (0 : Fin 4) = T_17_0 from by unfold Ttab; rfl]
    rw [show Wtab ⟨17, by omega⟩ (1 : Fin 4) = W_17_1 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨17, by omega⟩ (1 : Fin 4) = T_17_1 from by unfold Ttab; rfl]
    rw [show Wtab ⟨17, by omega⟩ (2 : Fin 4) = W_17_2 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨17, by omega⟩ (2 : Fin 4) = T_17_2 from by unfold Ttab; rfl]
    rw [show Wtab ⟨17, by omega⟩ (3 : Fin 4) = W_17_3 from by unfold Wtab; rfl] at hw
    rw [show Ttab ⟨17, by omega⟩ (3 : Fin 4) = T_17_3 from by unfold Ttab; rfl]
    exact scale_sum_nn4 hpf.le (pow_pos h1 11) (pow_pos h2 11) (W_eval_17_0 hp hq) (W_eval_17_1 hp hq) (W_eval_17_2 hp hq) (W_eval_17_3 hp hq) hw
def uTab (u v : ℝ) : Fin 18 → Fin 3 → E := fun _ => ![pt u v 0, pt u v 2, pt u v 5]
def vTab (u v : ℝ) (j : Fin 18) : Fin 3 → E :=
  match j.val with
  | 0 => ![pt u v 1, pt u v 4, pt u v 6]
  | 1 => ![pt u v 1, pt u v 4, pt u v 6]
  | 2 => ![pt u v 1, pt u v 4, pt u v 6]
  | 3 => ![pt u v 1, pt u v 6, pt u v 4]
  | 4 => ![pt u v 1, pt u v 6, pt u v 4]
  | 5 => ![pt u v 4, pt u v 1, pt u v 6]
  | 6 => ![pt u v 4, pt u v 6, pt u v 1]
  | 7 => ![pt u v 4, pt u v 6, pt u v 1]
  | 8 => ![pt u v 4, pt u v 6, pt u v 1]
  | 9 => ![pt u v 4, pt u v 6, pt u v 1]
  | 10 => ![pt u v 6, pt u v 1, pt u v 4]
  | 11 => ![pt u v 6, pt u v 1, pt u v 4]
  | 12 => ![pt u v 6, pt u v 1, pt u v 4]
  | 13 => ![pt u v 6, pt u v 1, pt u v 4]
  | 14 => ![pt u v 6, pt u v 4, pt u v 1]
  | 15 => ![pt u v 6, pt u v 4, pt u v 1]
  | 16 => ![pt u v 6, pt u v 4, pt u v 1]
  | 17 => ![pt u v 6, pt u v 4, pt u v 1]
  | _ => ![pt u v 1, pt u v 4, pt u v 6]
def wTab (u v : ℝ) (j : Fin 18) : Fin 3 → E :=
  match j.val with
  | 0 => ![pt u v 3, pt u v 8, pt u v 7]
  | 1 => ![pt u v 8, pt u v 3, pt u v 7]
  | 2 => ![pt u v 8, pt u v 7, pt u v 3]
  | 3 => ![pt u v 3, pt u v 7, pt u v 8]
  | 4 => ![pt u v 8, pt u v 7, pt u v 3]
  | 5 => ![pt u v 7, pt u v 3, pt u v 8]
  | 6 => ![pt u v 3, pt u v 7, pt u v 8]
  | 7 => ![pt u v 3, pt u v 8, pt u v 7]
  | 8 => ![pt u v 7, pt u v 3, pt u v 8]
  | 9 => ![pt u v 7, pt u v 8, pt u v 3]
  | 10 => ![pt u v 7, pt u v 3, pt u v 8]
  | 11 => ![pt u v 7, pt u v 8, pt u v 3]
  | 12 => ![pt u v 8, pt u v 3, pt u v 7]
  | 13 => ![pt u v 8, pt u v 7, pt u v 3]
  | 14 => ![pt u v 7, pt u v 3, pt u v 8]
  | 15 => ![pt u v 7, pt u v 8, pt u v 3]
  | 16 => ![pt u v 8, pt u v 3, pt u v 7]
  | 17 => ![pt u v 8, pt u v 7, pt u v 3]
  | _ => ![pt u v 3, pt u v 7, pt u v 8]
lemma vTab_slice {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u)
    (j : Fin 18) : vTab u v j ∈ Dual.slice 3 (Skew.beveled (R_uv u v) (H_uv u v) (J_uv u v)) (common u v) := by
  fin_cases j
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 1
      · exact mem_pt hu hu1 hband hvu 4
      · exact mem_pt hu hu1 hband hvu 6
    · have hs := sum_Y u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [vTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 1
      · exact mem_pt hu hu1 hband hvu 4
      · exact mem_pt hu hu1 hband hvu 6
    · have hs := sum_Y u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [vTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 1
      · exact mem_pt hu hu1 hband hvu 4
      · exact mem_pt hu hu1 hband hvu 6
    · have hs := sum_Y u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [vTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 1
      · exact mem_pt hu hu1 hband hvu 6
      · exact mem_pt hu hu1 hband hvu 4
    · have hs := sum_Y u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [vTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 1
      · exact mem_pt hu hu1 hband hvu 6
      · exact mem_pt hu hu1 hband hvu 4
    · have hs := sum_Y u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [vTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 4
      · exact mem_pt hu hu1 hband hvu 1
      · exact mem_pt hu hu1 hband hvu 6
    · have hs := sum_Y u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [vTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 4
      · exact mem_pt hu hu1 hband hvu 6
      · exact mem_pt hu hu1 hband hvu 1
    · have hs := sum_Y u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [vTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 4
      · exact mem_pt hu hu1 hband hvu 6
      · exact mem_pt hu hu1 hband hvu 1
    · have hs := sum_Y u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [vTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 4
      · exact mem_pt hu hu1 hband hvu 6
      · exact mem_pt hu hu1 hband hvu 1
    · have hs := sum_Y u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [vTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 4
      · exact mem_pt hu hu1 hband hvu 6
      · exact mem_pt hu hu1 hband hvu 1
    · have hs := sum_Y u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [vTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 6
      · exact mem_pt hu hu1 hband hvu 1
      · exact mem_pt hu hu1 hband hvu 4
    · have hs := sum_Y u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [vTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 6
      · exact mem_pt hu hu1 hband hvu 1
      · exact mem_pt hu hu1 hband hvu 4
    · have hs := sum_Y u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [vTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 6
      · exact mem_pt hu hu1 hband hvu 1
      · exact mem_pt hu hu1 hband hvu 4
    · have hs := sum_Y u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [vTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 6
      · exact mem_pt hu hu1 hband hvu 1
      · exact mem_pt hu hu1 hband hvu 4
    · have hs := sum_Y u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [vTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 6
      · exact mem_pt hu hu1 hband hvu 4
      · exact mem_pt hu hu1 hband hvu 1
    · have hs := sum_Y u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [vTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 6
      · exact mem_pt hu hu1 hband hvu 4
      · exact mem_pt hu hu1 hband hvu 1
    · have hs := sum_Y u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [vTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 6
      · exact mem_pt hu hu1 hband hvu 4
      · exact mem_pt hu hu1 hband hvu 1
    · have hs := sum_Y u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [vTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 6
      · exact mem_pt hu hu1 hband hvu 4
      · exact mem_pt hu hu1 hband hvu 1
    · have hs := sum_Y u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [vTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
lemma wTab_slice {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u)
    (j : Fin 18) : wTab u v j ∈ Dual.slice 3 (Skew.beveled (R_uv u v) (H_uv u v) (J_uv u v)) (common u v) := by
  fin_cases j
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 3
      · exact mem_pt hu hu1 hband hvu 8
      · exact mem_pt hu hu1 hband hvu 7
    · have hs := sum_Z u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [wTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 8
      · exact mem_pt hu hu1 hband hvu 3
      · exact mem_pt hu hu1 hband hvu 7
    · have hs := sum_Z u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [wTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 8
      · exact mem_pt hu hu1 hband hvu 7
      · exact mem_pt hu hu1 hband hvu 3
    · have hs := sum_Z u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [wTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 3
      · exact mem_pt hu hu1 hband hvu 7
      · exact mem_pt hu hu1 hband hvu 8
    · have hs := sum_Z u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [wTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 8
      · exact mem_pt hu hu1 hband hvu 7
      · exact mem_pt hu hu1 hband hvu 3
    · have hs := sum_Z u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [wTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 7
      · exact mem_pt hu hu1 hband hvu 3
      · exact mem_pt hu hu1 hband hvu 8
    · have hs := sum_Z u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [wTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 3
      · exact mem_pt hu hu1 hband hvu 7
      · exact mem_pt hu hu1 hband hvu 8
    · have hs := sum_Z u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [wTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 3
      · exact mem_pt hu hu1 hband hvu 8
      · exact mem_pt hu hu1 hband hvu 7
    · have hs := sum_Z u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [wTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 7
      · exact mem_pt hu hu1 hband hvu 3
      · exact mem_pt hu hu1 hband hvu 8
    · have hs := sum_Z u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [wTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 7
      · exact mem_pt hu hu1 hband hvu 8
      · exact mem_pt hu hu1 hband hvu 3
    · have hs := sum_Z u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [wTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 7
      · exact mem_pt hu hu1 hband hvu 3
      · exact mem_pt hu hu1 hband hvu 8
    · have hs := sum_Z u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [wTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 7
      · exact mem_pt hu hu1 hband hvu 8
      · exact mem_pt hu hu1 hband hvu 3
    · have hs := sum_Z u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [wTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 8
      · exact mem_pt hu hu1 hband hvu 3
      · exact mem_pt hu hu1 hband hvu 7
    · have hs := sum_Z u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [wTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 8
      · exact mem_pt hu hu1 hband hvu 7
      · exact mem_pt hu hu1 hband hvu 3
    · have hs := sum_Z u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [wTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 7
      · exact mem_pt hu hu1 hband hvu 3
      · exact mem_pt hu hu1 hband hvu 8
    · have hs := sum_Z u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [wTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 7
      · exact mem_pt hu hu1 hband hvu 8
      · exact mem_pt hu hu1 hband hvu 3
    · have hs := sum_Z u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [wTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 8
      · exact mem_pt hu hu1 hband hvu 3
      · exact mem_pt hu hu1 hband hvu 7
    · have hs := sum_Z u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [wTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · exact mem_pt hu hu1 hband hvu 8
      · exact mem_pt hu hu1 hband hvu 7
      · exact mem_pt hu hu1 hband hvu 3
    · have hs := sum_Z u v; rw [Fin.sum_univ_three] at hs ⊢
      dsimp [wTab]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hs ⊢
      rw [← hs]; try abel
lemma proper_tab {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (j : Fin 18) :
    Proper (uTab (U_pq p q) (V_pq p q) j) (vTab (U_pq p q) (V_pq p q) j) (wTab (U_pq p q) (V_pq p q) j) := by
  intro i; fin_cases j <;> fin_cases i
  · exact det_ne_t013 hp hq
  · exact det_ne_t248 hp hq
  · exact det_ne_t567 hp hq
  · exact det_ne_t018 hp hq
  · exact det_ne_t243 hp hq
  · exact det_ne_t567 hp hq
  · exact det_ne_t018 hp hq
  · exact det_ne_t247 hp hq
  · exact det_ne_t563 hp hq
  · exact det_ne_t013 hp hq
  · exact det_ne_t267 hp hq
  · exact det_ne_t548 hp hq
  · exact det_ne_t018 hp hq
  · exact det_ne_t267 hp hq
  · exact det_ne_t543 hp hq
  · exact det_ne_t047 hp hq
  · exact det_ne_t213 hp hq
  · exact det_ne_t568 hp hq
  · exact det_ne_t043 hp hq
  · exact det_ne_t267 hp hq
  · exact det_ne_t518 hp hq
  · exact det_ne_t043 hp hq
  · exact det_ne_t268 hp hq
  · exact det_ne_t517 hp hq
  · exact det_ne_t047 hp hq
  · exact det_ne_t263 hp hq
  · exact det_ne_t518 hp hq
  · exact det_ne_t047 hp hq
  · exact det_ne_t268 hp hq
  · exact det_ne_t513 hp hq
  · exact det_ne_t067 hp hq
  · exact det_ne_t213 hp hq
  · exact det_ne_t548 hp hq
  · exact det_ne_t067 hp hq
  · exact det_ne_t218 hp hq
  · exact det_ne_t543 hp hq
  · exact det_ne_t068 hp hq
  · exact det_ne_t213 hp hq
  · exact det_ne_t547 hp hq
  · exact det_ne_t068 hp hq
  · exact det_ne_t217 hp hq
  · exact det_ne_t543 hp hq
  · exact det_ne_t067 hp hq
  · exact det_ne_t243 hp hq
  · exact det_ne_t518 hp hq
  · exact det_ne_t067 hp hq
  · exact det_ne_t248 hp hq
  · exact det_ne_t513 hp hq
  · exact det_ne_t068 hp hq
  · exact det_ne_t243 hp hq
  · exact det_ne_t517 hp hq
  · exact det_ne_t068 hp hq
  · exact det_ne_t247 hp hq
  · exact det_ne_t513 hp hq
set_option maxHeartbeats 4000000 in
lemma covers_id {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (f : Fin 4 → ℝ) (hf : 0 < f 3)
    (F : E → E → ℝ) (hF : PathLaw F) :
    let u := U_pq p q; let v := V_pq p q
    let den := val u v d_uv * f 3
    boundary F (pt u v 0) (pt u v 1) (pt u v 2) (pt u v 3) (pt u v 4) =
      ∑ j : Fin 18, (Tval u v f j / den) * cost F (uTab u v j) (vTab u v j) (wTab u v j) := by
  intro u v den
  have hden : den ≠ 0 := (mul_pos (d_pos hp hq) hf).ne'
  apply mul_left_cancel₀ hden
  have hpull : den * ∑ j : Fin 18, (Tval u v f j / den) * cost F (uTab u v j) (vTab u v j) (wTab u v j) =
      ∑ j : Fin 18, Tval u v f j * cost F (uTab u v j) (vTab u v j) (wTab u v j) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; field_simp
  rw [hpull]
  let G := liftF F (pt u v 0)
  have hbd : boundary F (pt u v 0) (pt u v 1) (pt u v 2) (pt u v 3) (pt u v 4) =
      G (pt u v 1) (pt u v 2) + G (pt u v 2) (pt u v 3) + G (pt u v 3) (pt u v 4) := by
    rw [← liftF_bound_eq hF, liftF_bound hF]
  have hrt (a b c : E) : ratio F a b c = circulation G a b c / det a b c := by
    rw [ratio_eq_circ, liftF_circ hF]
  have hT (j : Fin 18) : Tval u v f j * cost F (uTab u v j) (vTab u v j) (wTab u v j) =
      ∑ i : Fin 3, (Tval u v f j / det (uTab u v j i) (vTab u v j i) (wTab u v j i)) *
        circulation G (uTab u v j i) (vTab u v j i) (wTab u v j i) := by
    unfold cost; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [hrt]; ring
  simp_rw [hT]
  let ctri (ti : Fin 24) : ℝ := ∑ k : Fin 4, val u v (Ctab ti k) * f k
  have hT_0 : Tval u v f ⟨0, by omega⟩ = val u v T_0_0 * f 0 + val u v T_0_1 * f 1 + val u v T_0_2 * f 2 + val u v T_0_3 * f 3 := by
    dsimp only [Tval]; rw [Fin.sum_univ_four]; rw [show Ttab ⟨0, by omega⟩ (0 : Fin 4) = T_0_0 from by unfold Ttab; rfl, show Ttab ⟨0, by omega⟩ (1 : Fin 4) = T_0_1 from by unfold Ttab; rfl, show Ttab ⟨0, by omega⟩ (2 : Fin 4) = T_0_2 from by unfold Ttab; rfl, show Ttab ⟨0, by omega⟩ (3 : Fin 4) = T_0_3 from by unfold Ttab; rfl]
  have hT_1 : Tval u v f ⟨1, by omega⟩ = val u v T_1_0 * f 0 + val u v T_1_1 * f 1 + val u v T_1_2 * f 2 + val u v T_1_3 * f 3 := by
    dsimp only [Tval]; rw [Fin.sum_univ_four]; rw [show Ttab ⟨1, by omega⟩ (0 : Fin 4) = T_1_0 from by unfold Ttab; rfl, show Ttab ⟨1, by omega⟩ (1 : Fin 4) = T_1_1 from by unfold Ttab; rfl, show Ttab ⟨1, by omega⟩ (2 : Fin 4) = T_1_2 from by unfold Ttab; rfl, show Ttab ⟨1, by omega⟩ (3 : Fin 4) = T_1_3 from by unfold Ttab; rfl]
  have hT_2 : Tval u v f ⟨2, by omega⟩ = val u v T_2_0 * f 0 + val u v T_2_1 * f 1 + val u v T_2_2 * f 2 + val u v T_2_3 * f 3 := by
    dsimp only [Tval]; rw [Fin.sum_univ_four]; rw [show Ttab ⟨2, by omega⟩ (0 : Fin 4) = T_2_0 from by unfold Ttab; rfl, show Ttab ⟨2, by omega⟩ (1 : Fin 4) = T_2_1 from by unfold Ttab; rfl, show Ttab ⟨2, by omega⟩ (2 : Fin 4) = T_2_2 from by unfold Ttab; rfl, show Ttab ⟨2, by omega⟩ (3 : Fin 4) = T_2_3 from by unfold Ttab; rfl]
  have hT_3 : Tval u v f ⟨3, by omega⟩ = val u v T_3_0 * f 0 + val u v T_3_1 * f 1 + val u v T_3_2 * f 2 + val u v T_3_3 * f 3 := by
    dsimp only [Tval]; rw [Fin.sum_univ_four]; rw [show Ttab ⟨3, by omega⟩ (0 : Fin 4) = T_3_0 from by unfold Ttab; rfl, show Ttab ⟨3, by omega⟩ (1 : Fin 4) = T_3_1 from by unfold Ttab; rfl, show Ttab ⟨3, by omega⟩ (2 : Fin 4) = T_3_2 from by unfold Ttab; rfl, show Ttab ⟨3, by omega⟩ (3 : Fin 4) = T_3_3 from by unfold Ttab; rfl]
  have hT_4 : Tval u v f ⟨4, by omega⟩ = val u v T_4_0 * f 0 + val u v T_4_1 * f 1 + val u v T_4_2 * f 2 + val u v T_4_3 * f 3 := by
    dsimp only [Tval]; rw [Fin.sum_univ_four]; rw [show Ttab ⟨4, by omega⟩ (0 : Fin 4) = T_4_0 from by unfold Ttab; rfl, show Ttab ⟨4, by omega⟩ (1 : Fin 4) = T_4_1 from by unfold Ttab; rfl, show Ttab ⟨4, by omega⟩ (2 : Fin 4) = T_4_2 from by unfold Ttab; rfl, show Ttab ⟨4, by omega⟩ (3 : Fin 4) = T_4_3 from by unfold Ttab; rfl]
  have hT_5 : Tval u v f ⟨5, by omega⟩ = val u v T_5_0 * f 0 + val u v T_5_1 * f 1 + val u v T_5_2 * f 2 + val u v T_5_3 * f 3 := by
    dsimp only [Tval]; rw [Fin.sum_univ_four]; rw [show Ttab ⟨5, by omega⟩ (0 : Fin 4) = T_5_0 from by unfold Ttab; rfl, show Ttab ⟨5, by omega⟩ (1 : Fin 4) = T_5_1 from by unfold Ttab; rfl, show Ttab ⟨5, by omega⟩ (2 : Fin 4) = T_5_2 from by unfold Ttab; rfl, show Ttab ⟨5, by omega⟩ (3 : Fin 4) = T_5_3 from by unfold Ttab; rfl]
  have hT_6 : Tval u v f ⟨6, by omega⟩ = val u v T_6_0 * f 0 + val u v T_6_1 * f 1 + val u v T_6_2 * f 2 + val u v T_6_3 * f 3 := by
    dsimp only [Tval]; rw [Fin.sum_univ_four]; rw [show Ttab ⟨6, by omega⟩ (0 : Fin 4) = T_6_0 from by unfold Ttab; rfl, show Ttab ⟨6, by omega⟩ (1 : Fin 4) = T_6_1 from by unfold Ttab; rfl, show Ttab ⟨6, by omega⟩ (2 : Fin 4) = T_6_2 from by unfold Ttab; rfl, show Ttab ⟨6, by omega⟩ (3 : Fin 4) = T_6_3 from by unfold Ttab; rfl]
  have hT_7 : Tval u v f ⟨7, by omega⟩ = val u v T_7_0 * f 0 + val u v T_7_1 * f 1 + val u v T_7_2 * f 2 + val u v T_7_3 * f 3 := by
    dsimp only [Tval]; rw [Fin.sum_univ_four]; rw [show Ttab ⟨7, by omega⟩ (0 : Fin 4) = T_7_0 from by unfold Ttab; rfl, show Ttab ⟨7, by omega⟩ (1 : Fin 4) = T_7_1 from by unfold Ttab; rfl, show Ttab ⟨7, by omega⟩ (2 : Fin 4) = T_7_2 from by unfold Ttab; rfl, show Ttab ⟨7, by omega⟩ (3 : Fin 4) = T_7_3 from by unfold Ttab; rfl]
  have hT_8 : Tval u v f ⟨8, by omega⟩ = val u v T_8_0 * f 0 + val u v T_8_1 * f 1 + val u v T_8_2 * f 2 + val u v T_8_3 * f 3 := by
    dsimp only [Tval]; rw [Fin.sum_univ_four]; rw [show Ttab ⟨8, by omega⟩ (0 : Fin 4) = T_8_0 from by unfold Ttab; rfl, show Ttab ⟨8, by omega⟩ (1 : Fin 4) = T_8_1 from by unfold Ttab; rfl, show Ttab ⟨8, by omega⟩ (2 : Fin 4) = T_8_2 from by unfold Ttab; rfl, show Ttab ⟨8, by omega⟩ (3 : Fin 4) = T_8_3 from by unfold Ttab; rfl]
  have hT_9 : Tval u v f ⟨9, by omega⟩ = val u v T_9_0 * f 0 + val u v T_9_1 * f 1 + val u v T_9_2 * f 2 + val u v T_9_3 * f 3 := by
    dsimp only [Tval]; rw [Fin.sum_univ_four]; rw [show Ttab ⟨9, by omega⟩ (0 : Fin 4) = T_9_0 from by unfold Ttab; rfl, show Ttab ⟨9, by omega⟩ (1 : Fin 4) = T_9_1 from by unfold Ttab; rfl, show Ttab ⟨9, by omega⟩ (2 : Fin 4) = T_9_2 from by unfold Ttab; rfl, show Ttab ⟨9, by omega⟩ (3 : Fin 4) = T_9_3 from by unfold Ttab; rfl]
  have hT_10 : Tval u v f ⟨10, by omega⟩ = val u v T_10_0 * f 0 + val u v T_10_1 * f 1 + val u v T_10_2 * f 2 + val u v T_10_3 * f 3 := by
    dsimp only [Tval]; rw [Fin.sum_univ_four]; rw [show Ttab ⟨10, by omega⟩ (0 : Fin 4) = T_10_0 from by unfold Ttab; rfl, show Ttab ⟨10, by omega⟩ (1 : Fin 4) = T_10_1 from by unfold Ttab; rfl, show Ttab ⟨10, by omega⟩ (2 : Fin 4) = T_10_2 from by unfold Ttab; rfl, show Ttab ⟨10, by omega⟩ (3 : Fin 4) = T_10_3 from by unfold Ttab; rfl]
  have hT_11 : Tval u v f ⟨11, by omega⟩ = val u v T_11_0 * f 0 + val u v T_11_1 * f 1 + val u v T_11_2 * f 2 + val u v T_11_3 * f 3 := by
    dsimp only [Tval]; rw [Fin.sum_univ_four]; rw [show Ttab ⟨11, by omega⟩ (0 : Fin 4) = T_11_0 from by unfold Ttab; rfl, show Ttab ⟨11, by omega⟩ (1 : Fin 4) = T_11_1 from by unfold Ttab; rfl, show Ttab ⟨11, by omega⟩ (2 : Fin 4) = T_11_2 from by unfold Ttab; rfl, show Ttab ⟨11, by omega⟩ (3 : Fin 4) = T_11_3 from by unfold Ttab; rfl]
  have hT_12 : Tval u v f ⟨12, by omega⟩ = val u v T_12_0 * f 0 + val u v T_12_1 * f 1 + val u v T_12_2 * f 2 + val u v T_12_3 * f 3 := by
    dsimp only [Tval]; rw [Fin.sum_univ_four]; rw [show Ttab ⟨12, by omega⟩ (0 : Fin 4) = T_12_0 from by unfold Ttab; rfl, show Ttab ⟨12, by omega⟩ (1 : Fin 4) = T_12_1 from by unfold Ttab; rfl, show Ttab ⟨12, by omega⟩ (2 : Fin 4) = T_12_2 from by unfold Ttab; rfl, show Ttab ⟨12, by omega⟩ (3 : Fin 4) = T_12_3 from by unfold Ttab; rfl]
  have hT_13 : Tval u v f ⟨13, by omega⟩ = val u v T_13_0 * f 0 + val u v T_13_1 * f 1 + val u v T_13_2 * f 2 + val u v T_13_3 * f 3 := by
    dsimp only [Tval]; rw [Fin.sum_univ_four]; rw [show Ttab ⟨13, by omega⟩ (0 : Fin 4) = T_13_0 from by unfold Ttab; rfl, show Ttab ⟨13, by omega⟩ (1 : Fin 4) = T_13_1 from by unfold Ttab; rfl, show Ttab ⟨13, by omega⟩ (2 : Fin 4) = T_13_2 from by unfold Ttab; rfl, show Ttab ⟨13, by omega⟩ (3 : Fin 4) = T_13_3 from by unfold Ttab; rfl]
  have hT_14 : Tval u v f ⟨14, by omega⟩ = val u v T_14_0 * f 0 + val u v T_14_1 * f 1 + val u v T_14_2 * f 2 + val u v T_14_3 * f 3 := by
    dsimp only [Tval]; rw [Fin.sum_univ_four]; rw [show Ttab ⟨14, by omega⟩ (0 : Fin 4) = T_14_0 from by unfold Ttab; rfl, show Ttab ⟨14, by omega⟩ (1 : Fin 4) = T_14_1 from by unfold Ttab; rfl, show Ttab ⟨14, by omega⟩ (2 : Fin 4) = T_14_2 from by unfold Ttab; rfl, show Ttab ⟨14, by omega⟩ (3 : Fin 4) = T_14_3 from by unfold Ttab; rfl]
  have hT_15 : Tval u v f ⟨15, by omega⟩ = val u v T_15_0 * f 0 + val u v T_15_1 * f 1 + val u v T_15_2 * f 2 + val u v T_15_3 * f 3 := by
    dsimp only [Tval]; rw [Fin.sum_univ_four]; rw [show Ttab ⟨15, by omega⟩ (0 : Fin 4) = T_15_0 from by unfold Ttab; rfl, show Ttab ⟨15, by omega⟩ (1 : Fin 4) = T_15_1 from by unfold Ttab; rfl, show Ttab ⟨15, by omega⟩ (2 : Fin 4) = T_15_2 from by unfold Ttab; rfl, show Ttab ⟨15, by omega⟩ (3 : Fin 4) = T_15_3 from by unfold Ttab; rfl]
  have hT_16 : Tval u v f ⟨16, by omega⟩ = val u v T_16_0 * f 0 + val u v T_16_1 * f 1 + val u v T_16_2 * f 2 + val u v T_16_3 * f 3 := by
    dsimp only [Tval]; rw [Fin.sum_univ_four]; rw [show Ttab ⟨16, by omega⟩ (0 : Fin 4) = T_16_0 from by unfold Ttab; rfl, show Ttab ⟨16, by omega⟩ (1 : Fin 4) = T_16_1 from by unfold Ttab; rfl, show Ttab ⟨16, by omega⟩ (2 : Fin 4) = T_16_2 from by unfold Ttab; rfl, show Ttab ⟨16, by omega⟩ (3 : Fin 4) = T_16_3 from by unfold Ttab; rfl]
  have hT_17 : Tval u v f ⟨17, by omega⟩ = val u v T_17_0 * f 0 + val u v T_17_1 * f 1 + val u v T_17_2 * f 2 + val u v T_17_3 * f 3 := by
    dsimp only [Tval]; rw [Fin.sum_univ_four]; rw [show Ttab ⟨17, by omega⟩ (0 : Fin 4) = T_17_0 from by unfold Ttab; rfl, show Ttab ⟨17, by omega⟩ (1 : Fin 4) = T_17_1 from by unfold Ttab; rfl, show Ttab ⟨17, by omega⟩ (2 : Fin 4) = T_17_2 from by unfold Ttab; rfl, show Ttab ⟨17, by omega⟩ (3 : Fin 4) = T_17_3 from by unfold Ttab; rfl]
  have hC_0 : ctri ⟨0, by omega⟩ = val u v C_0_0 * f 0 + val u v C_0_1 * f 1 + val u v C_0_2 * f 2 + val u v C_0_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨0, by omega⟩ (0 : Fin 4) = C_0_0 from by unfold Ctab; rfl, show Ctab ⟨0, by omega⟩ (1 : Fin 4) = C_0_1 from by unfold Ctab; rfl, show Ctab ⟨0, by omega⟩ (2 : Fin 4) = C_0_2 from by unfold Ctab; rfl, show Ctab ⟨0, by omega⟩ (3 : Fin 4) = C_0_3 from by unfold Ctab; rfl]
  have hC_1 : ctri ⟨1, by omega⟩ = val u v C_1_0 * f 0 + val u v C_1_1 * f 1 + val u v C_1_2 * f 2 + val u v C_1_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨1, by omega⟩ (0 : Fin 4) = C_1_0 from by unfold Ctab; rfl, show Ctab ⟨1, by omega⟩ (1 : Fin 4) = C_1_1 from by unfold Ctab; rfl, show Ctab ⟨1, by omega⟩ (2 : Fin 4) = C_1_2 from by unfold Ctab; rfl, show Ctab ⟨1, by omega⟩ (3 : Fin 4) = C_1_3 from by unfold Ctab; rfl]
  have hC_2 : ctri ⟨2, by omega⟩ = val u v C_2_0 * f 0 + val u v C_2_1 * f 1 + val u v C_2_2 * f 2 + val u v C_2_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨2, by omega⟩ (0 : Fin 4) = C_2_0 from by unfold Ctab; rfl, show Ctab ⟨2, by omega⟩ (1 : Fin 4) = C_2_1 from by unfold Ctab; rfl, show Ctab ⟨2, by omega⟩ (2 : Fin 4) = C_2_2 from by unfold Ctab; rfl, show Ctab ⟨2, by omega⟩ (3 : Fin 4) = C_2_3 from by unfold Ctab; rfl]
  have hC_3 : ctri ⟨3, by omega⟩ = val u v C_3_0 * f 0 + val u v C_3_1 * f 1 + val u v C_3_2 * f 2 + val u v C_3_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨3, by omega⟩ (0 : Fin 4) = C_3_0 from by unfold Ctab; rfl, show Ctab ⟨3, by omega⟩ (1 : Fin 4) = C_3_1 from by unfold Ctab; rfl, show Ctab ⟨3, by omega⟩ (2 : Fin 4) = C_3_2 from by unfold Ctab; rfl, show Ctab ⟨3, by omega⟩ (3 : Fin 4) = C_3_3 from by unfold Ctab; rfl]
  have hC_4 : ctri ⟨4, by omega⟩ = val u v C_4_0 * f 0 + val u v C_4_1 * f 1 + val u v C_4_2 * f 2 + val u v C_4_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨4, by omega⟩ (0 : Fin 4) = C_4_0 from by unfold Ctab; rfl, show Ctab ⟨4, by omega⟩ (1 : Fin 4) = C_4_1 from by unfold Ctab; rfl, show Ctab ⟨4, by omega⟩ (2 : Fin 4) = C_4_2 from by unfold Ctab; rfl, show Ctab ⟨4, by omega⟩ (3 : Fin 4) = C_4_3 from by unfold Ctab; rfl]
  have hC_5 : ctri ⟨5, by omega⟩ = val u v C_5_0 * f 0 + val u v C_5_1 * f 1 + val u v C_5_2 * f 2 + val u v C_5_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨5, by omega⟩ (0 : Fin 4) = C_5_0 from by unfold Ctab; rfl, show Ctab ⟨5, by omega⟩ (1 : Fin 4) = C_5_1 from by unfold Ctab; rfl, show Ctab ⟨5, by omega⟩ (2 : Fin 4) = C_5_2 from by unfold Ctab; rfl, show Ctab ⟨5, by omega⟩ (3 : Fin 4) = C_5_3 from by unfold Ctab; rfl]
  have hC_6 : ctri ⟨6, by omega⟩ = val u v C_6_0 * f 0 + val u v C_6_1 * f 1 + val u v C_6_2 * f 2 + val u v C_6_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨6, by omega⟩ (0 : Fin 4) = C_6_0 from by unfold Ctab; rfl, show Ctab ⟨6, by omega⟩ (1 : Fin 4) = C_6_1 from by unfold Ctab; rfl, show Ctab ⟨6, by omega⟩ (2 : Fin 4) = C_6_2 from by unfold Ctab; rfl, show Ctab ⟨6, by omega⟩ (3 : Fin 4) = C_6_3 from by unfold Ctab; rfl]
  have hC_7 : ctri ⟨7, by omega⟩ = val u v C_7_0 * f 0 + val u v C_7_1 * f 1 + val u v C_7_2 * f 2 + val u v C_7_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨7, by omega⟩ (0 : Fin 4) = C_7_0 from by unfold Ctab; rfl, show Ctab ⟨7, by omega⟩ (1 : Fin 4) = C_7_1 from by unfold Ctab; rfl, show Ctab ⟨7, by omega⟩ (2 : Fin 4) = C_7_2 from by unfold Ctab; rfl, show Ctab ⟨7, by omega⟩ (3 : Fin 4) = C_7_3 from by unfold Ctab; rfl]
  have hC_8 : ctri ⟨8, by omega⟩ = val u v C_8_0 * f 0 + val u v C_8_1 * f 1 + val u v C_8_2 * f 2 + val u v C_8_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨8, by omega⟩ (0 : Fin 4) = C_8_0 from by unfold Ctab; rfl, show Ctab ⟨8, by omega⟩ (1 : Fin 4) = C_8_1 from by unfold Ctab; rfl, show Ctab ⟨8, by omega⟩ (2 : Fin 4) = C_8_2 from by unfold Ctab; rfl, show Ctab ⟨8, by omega⟩ (3 : Fin 4) = C_8_3 from by unfold Ctab; rfl]
  have hC_9 : ctri ⟨9, by omega⟩ = val u v C_9_0 * f 0 + val u v C_9_1 * f 1 + val u v C_9_2 * f 2 + val u v C_9_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨9, by omega⟩ (0 : Fin 4) = C_9_0 from by unfold Ctab; rfl, show Ctab ⟨9, by omega⟩ (1 : Fin 4) = C_9_1 from by unfold Ctab; rfl, show Ctab ⟨9, by omega⟩ (2 : Fin 4) = C_9_2 from by unfold Ctab; rfl, show Ctab ⟨9, by omega⟩ (3 : Fin 4) = C_9_3 from by unfold Ctab; rfl]
  have hC_10 : ctri ⟨10, by omega⟩ = val u v C_10_0 * f 0 + val u v C_10_1 * f 1 + val u v C_10_2 * f 2 + val u v C_10_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨10, by omega⟩ (0 : Fin 4) = C_10_0 from by unfold Ctab; rfl, show Ctab ⟨10, by omega⟩ (1 : Fin 4) = C_10_1 from by unfold Ctab; rfl, show Ctab ⟨10, by omega⟩ (2 : Fin 4) = C_10_2 from by unfold Ctab; rfl, show Ctab ⟨10, by omega⟩ (3 : Fin 4) = C_10_3 from by unfold Ctab; rfl]
  have hC_11 : ctri ⟨11, by omega⟩ = val u v C_11_0 * f 0 + val u v C_11_1 * f 1 + val u v C_11_2 * f 2 + val u v C_11_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨11, by omega⟩ (0 : Fin 4) = C_11_0 from by unfold Ctab; rfl, show Ctab ⟨11, by omega⟩ (1 : Fin 4) = C_11_1 from by unfold Ctab; rfl, show Ctab ⟨11, by omega⟩ (2 : Fin 4) = C_11_2 from by unfold Ctab; rfl, show Ctab ⟨11, by omega⟩ (3 : Fin 4) = C_11_3 from by unfold Ctab; rfl]
  have hC_12 : ctri ⟨12, by omega⟩ = val u v C_12_0 * f 0 + val u v C_12_1 * f 1 + val u v C_12_2 * f 2 + val u v C_12_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨12, by omega⟩ (0 : Fin 4) = C_12_0 from by unfold Ctab; rfl, show Ctab ⟨12, by omega⟩ (1 : Fin 4) = C_12_1 from by unfold Ctab; rfl, show Ctab ⟨12, by omega⟩ (2 : Fin 4) = C_12_2 from by unfold Ctab; rfl, show Ctab ⟨12, by omega⟩ (3 : Fin 4) = C_12_3 from by unfold Ctab; rfl]
  have hC_13 : ctri ⟨13, by omega⟩ = val u v C_13_0 * f 0 + val u v C_13_1 * f 1 + val u v C_13_2 * f 2 + val u v C_13_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨13, by omega⟩ (0 : Fin 4) = C_13_0 from by unfold Ctab; rfl, show Ctab ⟨13, by omega⟩ (1 : Fin 4) = C_13_1 from by unfold Ctab; rfl, show Ctab ⟨13, by omega⟩ (2 : Fin 4) = C_13_2 from by unfold Ctab; rfl, show Ctab ⟨13, by omega⟩ (3 : Fin 4) = C_13_3 from by unfold Ctab; rfl]
  have hC_14 : ctri ⟨14, by omega⟩ = val u v C_14_0 * f 0 + val u v C_14_1 * f 1 + val u v C_14_2 * f 2 + val u v C_14_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨14, by omega⟩ (0 : Fin 4) = C_14_0 from by unfold Ctab; rfl, show Ctab ⟨14, by omega⟩ (1 : Fin 4) = C_14_1 from by unfold Ctab; rfl, show Ctab ⟨14, by omega⟩ (2 : Fin 4) = C_14_2 from by unfold Ctab; rfl, show Ctab ⟨14, by omega⟩ (3 : Fin 4) = C_14_3 from by unfold Ctab; rfl]
  have hC_15 : ctri ⟨15, by omega⟩ = val u v C_15_0 * f 0 + val u v C_15_1 * f 1 + val u v C_15_2 * f 2 + val u v C_15_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨15, by omega⟩ (0 : Fin 4) = C_15_0 from by unfold Ctab; rfl, show Ctab ⟨15, by omega⟩ (1 : Fin 4) = C_15_1 from by unfold Ctab; rfl, show Ctab ⟨15, by omega⟩ (2 : Fin 4) = C_15_2 from by unfold Ctab; rfl, show Ctab ⟨15, by omega⟩ (3 : Fin 4) = C_15_3 from by unfold Ctab; rfl]
  have hC_16 : ctri ⟨16, by omega⟩ = val u v C_16_0 * f 0 + val u v C_16_1 * f 1 + val u v C_16_2 * f 2 + val u v C_16_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨16, by omega⟩ (0 : Fin 4) = C_16_0 from by unfold Ctab; rfl, show Ctab ⟨16, by omega⟩ (1 : Fin 4) = C_16_1 from by unfold Ctab; rfl, show Ctab ⟨16, by omega⟩ (2 : Fin 4) = C_16_2 from by unfold Ctab; rfl, show Ctab ⟨16, by omega⟩ (3 : Fin 4) = C_16_3 from by unfold Ctab; rfl]
  have hC_17 : ctri ⟨17, by omega⟩ = val u v C_17_0 * f 0 + val u v C_17_1 * f 1 + val u v C_17_2 * f 2 + val u v C_17_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨17, by omega⟩ (0 : Fin 4) = C_17_0 from by unfold Ctab; rfl, show Ctab ⟨17, by omega⟩ (1 : Fin 4) = C_17_1 from by unfold Ctab; rfl, show Ctab ⟨17, by omega⟩ (2 : Fin 4) = C_17_2 from by unfold Ctab; rfl, show Ctab ⟨17, by omega⟩ (3 : Fin 4) = C_17_3 from by unfold Ctab; rfl]
  have hC_18 : ctri ⟨18, by omega⟩ = val u v C_18_0 * f 0 + val u v C_18_1 * f 1 + val u v C_18_2 * f 2 + val u v C_18_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨18, by omega⟩ (0 : Fin 4) = C_18_0 from by unfold Ctab; rfl, show Ctab ⟨18, by omega⟩ (1 : Fin 4) = C_18_1 from by unfold Ctab; rfl, show Ctab ⟨18, by omega⟩ (2 : Fin 4) = C_18_2 from by unfold Ctab; rfl, show Ctab ⟨18, by omega⟩ (3 : Fin 4) = C_18_3 from by unfold Ctab; rfl]
  have hC_19 : ctri ⟨19, by omega⟩ = val u v C_19_0 * f 0 + val u v C_19_1 * f 1 + val u v C_19_2 * f 2 + val u v C_19_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨19, by omega⟩ (0 : Fin 4) = C_19_0 from by unfold Ctab; rfl, show Ctab ⟨19, by omega⟩ (1 : Fin 4) = C_19_1 from by unfold Ctab; rfl, show Ctab ⟨19, by omega⟩ (2 : Fin 4) = C_19_2 from by unfold Ctab; rfl, show Ctab ⟨19, by omega⟩ (3 : Fin 4) = C_19_3 from by unfold Ctab; rfl]
  have hC_20 : ctri ⟨20, by omega⟩ = val u v C_20_0 * f 0 + val u v C_20_1 * f 1 + val u v C_20_2 * f 2 + val u v C_20_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨20, by omega⟩ (0 : Fin 4) = C_20_0 from by unfold Ctab; rfl, show Ctab ⟨20, by omega⟩ (1 : Fin 4) = C_20_1 from by unfold Ctab; rfl, show Ctab ⟨20, by omega⟩ (2 : Fin 4) = C_20_2 from by unfold Ctab; rfl, show Ctab ⟨20, by omega⟩ (3 : Fin 4) = C_20_3 from by unfold Ctab; rfl]
  have hC_21 : ctri ⟨21, by omega⟩ = val u v C_21_0 * f 0 + val u v C_21_1 * f 1 + val u v C_21_2 * f 2 + val u v C_21_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨21, by omega⟩ (0 : Fin 4) = C_21_0 from by unfold Ctab; rfl, show Ctab ⟨21, by omega⟩ (1 : Fin 4) = C_21_1 from by unfold Ctab; rfl, show Ctab ⟨21, by omega⟩ (2 : Fin 4) = C_21_2 from by unfold Ctab; rfl, show Ctab ⟨21, by omega⟩ (3 : Fin 4) = C_21_3 from by unfold Ctab; rfl]
  have hC_22 : ctri ⟨22, by omega⟩ = val u v C_22_0 * f 0 + val u v C_22_1 * f 1 + val u v C_22_2 * f 2 + val u v C_22_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨22, by omega⟩ (0 : Fin 4) = C_22_0 from by unfold Ctab; rfl, show Ctab ⟨22, by omega⟩ (1 : Fin 4) = C_22_1 from by unfold Ctab; rfl, show Ctab ⟨22, by omega⟩ (2 : Fin 4) = C_22_2 from by unfold Ctab; rfl, show Ctab ⟨22, by omega⟩ (3 : Fin 4) = C_22_3 from by unfold Ctab; rfl]
  have hC_23 : ctri ⟨23, by omega⟩ = val u v C_23_0 * f 0 + val u v C_23_1 * f 1 + val u v C_23_2 * f 2 + val u v C_23_3 * f 3 := by
    dsimp only [ctri]; rw [Fin.sum_univ_four]; rw [show Ctab ⟨23, by omega⟩ (0 : Fin 4) = C_23_0 from by unfold Ctab; rfl, show Ctab ⟨23, by omega⟩ (1 : Fin 4) = C_23_1 from by unfold Ctab; rfl, show Ctab ⟨23, by omega⟩ (2 : Fin 4) = C_23_2 from by unfold Ctab; rfl, show Ctab ⟨23, by omega⟩ (3 : Fin 4) = C_23_3 from by unfold Ctab; rfl]
  have htri_0 : (Tval u v f ⟨0, by omega⟩ + Tval u v f ⟨3, by omega⟩) / det (pt u v 0) (pt u v 1) (pt u v 3) = (1 : ℝ) * ctri ⟨0, by omega⟩ := by
    have hdne := det_ne_t013 hp hq
    have hdeq := det_eq_t013 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨0, by omega⟩ + Tval u v f ⟨3, by omega⟩) = ctri ⟨0, by omega⟩ * val u v dp_t013 := by
      rw [hT_0, hT_3, hC_0]
      have e0 := verified _ _ row_id_0_0 u v
      have e1 := verified _ _ row_id_0_1 u v
      have e2 := verified _ _ row_id_0_2 u v
      have e3 := verified _ _ row_id_0_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      have hs : ((val u v T_0_0 * f 0 + val u v T_0_1 * f 1 + val u v T_0_2 * f 2 + val u v T_0_3 * f 3) + (val u v T_3_0 * f 0 + val u v T_3_1 * f 1 + val u v T_3_2 * f 2 + val u v T_3_3 * f 3)) = (val u v T_0_0 + val u v T_3_0) * f 0 + (val u v T_0_1 + val u v T_3_1) * f 1 + (val u v T_0_2 + val u v T_3_2) * f 2 + (val u v T_0_3 + val u v T_3_3) * f 3 := by simp only [add_mul]; abel
      exact hs.trans (row_lc4 e0 e1 e2 e3)
    rw [hr, ← hdeq]; ring
  have htri_1 : (Tval u v f ⟨1, by omega⟩ + Tval u v f ⟨2, by omega⟩ + Tval u v f ⟨4, by omega⟩) / det (pt u v 0) (pt u v 1) (pt u v 8) = (1 : ℝ) * ctri ⟨1, by omega⟩ := by
    have hdne := det_ne_t018 hp hq
    have hdeq := det_eq_t018 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨1, by omega⟩ + Tval u v f ⟨2, by omega⟩ + Tval u v f ⟨4, by omega⟩) = ctri ⟨1, by omega⟩ * val u v dp_t018 := by
      rw [hT_1, hT_2, hT_4, hC_1]
      have e0 := verified _ _ row_id_1_0 u v
      have e1 := verified _ _ row_id_1_1 u v
      have e2 := verified _ _ row_id_1_2 u v
      have e3 := verified _ _ row_id_1_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      have hs : ((val u v T_1_0 * f 0 + val u v T_1_1 * f 1 + val u v T_1_2 * f 2 + val u v T_1_3 * f 3) + (val u v T_2_0 * f 0 + val u v T_2_1 * f 1 + val u v T_2_2 * f 2 + val u v T_2_3 * f 3) + (val u v T_4_0 * f 0 + val u v T_4_1 * f 1 + val u v T_4_2 * f 2 + val u v T_4_3 * f 3)) = (val u v T_1_0 + val u v T_2_0 + val u v T_4_0) * f 0 + (val u v T_1_1 + val u v T_2_1 + val u v T_4_1) * f 1 + (val u v T_1_2 + val u v T_2_2 + val u v T_4_2) * f 2 + (val u v T_1_3 + val u v T_2_3 + val u v T_4_3) * f 3 := by simp only [add_mul]; abel
      exact hs.trans (row_lc4 e0 e1 e2 e3)
    rw [hr, ← hdeq]; ring
  have htri_2 : (Tval u v f ⟨6, by omega⟩ + Tval u v f ⟨7, by omega⟩) / det (pt u v 0) (pt u v 4) (pt u v 3) = (-1 : ℝ) * ctri ⟨2, by omega⟩ := by
    have hdne := det_ne_t043 hp hq
    have hdeq := det_eq_t043 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨6, by omega⟩ + Tval u v f ⟨7, by omega⟩) = ctri ⟨2, by omega⟩ * val u v dp_t043 := by
      rw [hT_6, hT_7, hC_2]
      have e0 := verified _ _ row_id_2_0 u v
      have e1 := verified _ _ row_id_2_1 u v
      have e2 := verified _ _ row_id_2_2 u v
      have e3 := verified _ _ row_id_2_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      have hs : ((val u v T_6_0 * f 0 + val u v T_6_1 * f 1 + val u v T_6_2 * f 2 + val u v T_6_3 * f 3) + (val u v T_7_0 * f 0 + val u v T_7_1 * f 1 + val u v T_7_2 * f 2 + val u v T_7_3 * f 3)) = (val u v T_6_0 + val u v T_7_0) * f 0 + (val u v T_6_1 + val u v T_7_1) * f 1 + (val u v T_6_2 + val u v T_7_2) * f 2 + (val u v T_6_3 + val u v T_7_3) * f 3 := by simp only [add_mul]; abel
      exact hs.trans (row_lc4 e0 e1 e2 e3)
    rw [hr, ← hdeq]; ring
  have htri_3 : (Tval u v f ⟨5, by omega⟩ + Tval u v f ⟨8, by omega⟩ + Tval u v f ⟨9, by omega⟩) / det (pt u v 0) (pt u v 4) (pt u v 7) = (-1 : ℝ) * ctri ⟨3, by omega⟩ := by
    have hdne := det_ne_t047 hp hq
    have hdeq := det_eq_t047 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨5, by omega⟩ + Tval u v f ⟨8, by omega⟩ + Tval u v f ⟨9, by omega⟩) = ctri ⟨3, by omega⟩ * val u v dp_t047 := by
      rw [hT_5, hT_8, hT_9, hC_3]
      have e0 := verified _ _ row_id_3_0 u v
      have e1 := verified _ _ row_id_3_1 u v
      have e2 := verified _ _ row_id_3_2 u v
      have e3 := verified _ _ row_id_3_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      have hs : ((val u v T_5_0 * f 0 + val u v T_5_1 * f 1 + val u v T_5_2 * f 2 + val u v T_5_3 * f 3) + (val u v T_8_0 * f 0 + val u v T_8_1 * f 1 + val u v T_8_2 * f 2 + val u v T_8_3 * f 3) + (val u v T_9_0 * f 0 + val u v T_9_1 * f 1 + val u v T_9_2 * f 2 + val u v T_9_3 * f 3)) = (val u v T_5_0 + val u v T_8_0 + val u v T_9_0) * f 0 + (val u v T_5_1 + val u v T_8_1 + val u v T_9_1) * f 1 + (val u v T_5_2 + val u v T_8_2 + val u v T_9_2) * f 2 + (val u v T_5_3 + val u v T_8_3 + val u v T_9_3) * f 3 := by simp only [add_mul]; abel
      exact hs.trans (row_lc4 e0 e1 e2 e3)
    rw [hr, ← hdeq]; ring
  have htri_4 : (Tval u v f ⟨10, by omega⟩ + Tval u v f ⟨11, by omega⟩ + Tval u v f ⟨14, by omega⟩ + Tval u v f ⟨15, by omega⟩) / det (pt u v 0) (pt u v 6) (pt u v 7) = (-1 : ℝ) * ctri ⟨4, by omega⟩ := by
    have hdne := det_ne_t067 hp hq
    have hdeq := det_eq_t067 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨10, by omega⟩ + Tval u v f ⟨11, by omega⟩ + Tval u v f ⟨14, by omega⟩ + Tval u v f ⟨15, by omega⟩) = ctri ⟨4, by omega⟩ * val u v dp_t067 := by
      rw [hT_10, hT_11, hT_14, hT_15, hC_4]
      have e0 := verified _ _ row_id_4_0 u v
      have e1 := verified _ _ row_id_4_1 u v
      have e2 := verified _ _ row_id_4_2 u v
      have e3 := verified _ _ row_id_4_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      have hs : ((val u v T_10_0 * f 0 + val u v T_10_1 * f 1 + val u v T_10_2 * f 2 + val u v T_10_3 * f 3) + (val u v T_11_0 * f 0 + val u v T_11_1 * f 1 + val u v T_11_2 * f 2 + val u v T_11_3 * f 3) + (val u v T_14_0 * f 0 + val u v T_14_1 * f 1 + val u v T_14_2 * f 2 + val u v T_14_3 * f 3) + (val u v T_15_0 * f 0 + val u v T_15_1 * f 1 + val u v T_15_2 * f 2 + val u v T_15_3 * f 3)) = (val u v T_10_0 + val u v T_11_0 + val u v T_14_0 + val u v T_15_0) * f 0 + (val u v T_10_1 + val u v T_11_1 + val u v T_14_1 + val u v T_15_1) * f 1 + (val u v T_10_2 + val u v T_11_2 + val u v T_14_2 + val u v T_15_2) * f 2 + (val u v T_10_3 + val u v T_11_3 + val u v T_14_3 + val u v T_15_3) * f 3 := by simp only [add_mul]; abel
      exact hs.trans (row_lc4 e0 e1 e2 e3)
    rw [hr, ← hdeq]; ring
  have htri_5 : (Tval u v f ⟨12, by omega⟩ + Tval u v f ⟨13, by omega⟩ + Tval u v f ⟨16, by omega⟩ + Tval u v f ⟨17, by omega⟩) / det (pt u v 0) (pt u v 6) (pt u v 8) = (1 : ℝ) * ctri ⟨5, by omega⟩ := by
    have hdne := det_ne_t068 hp hq
    have hdeq := det_eq_t068 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨12, by omega⟩ + Tval u v f ⟨13, by omega⟩ + Tval u v f ⟨16, by omega⟩ + Tval u v f ⟨17, by omega⟩) = ctri ⟨5, by omega⟩ * val u v dp_t068 := by
      rw [hT_12, hT_13, hT_16, hT_17, hC_5]
      have e0 := verified _ _ row_id_5_0 u v
      have e1 := verified _ _ row_id_5_1 u v
      have e2 := verified _ _ row_id_5_2 u v
      have e3 := verified _ _ row_id_5_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      have hs : ((val u v T_12_0 * f 0 + val u v T_12_1 * f 1 + val u v T_12_2 * f 2 + val u v T_12_3 * f 3) + (val u v T_13_0 * f 0 + val u v T_13_1 * f 1 + val u v T_13_2 * f 2 + val u v T_13_3 * f 3) + (val u v T_16_0 * f 0 + val u v T_16_1 * f 1 + val u v T_16_2 * f 2 + val u v T_16_3 * f 3) + (val u v T_17_0 * f 0 + val u v T_17_1 * f 1 + val u v T_17_2 * f 2 + val u v T_17_3 * f 3)) = (val u v T_12_0 + val u v T_13_0 + val u v T_16_0 + val u v T_17_0) * f 0 + (val u v T_12_1 + val u v T_13_1 + val u v T_16_1 + val u v T_17_1) * f 1 + (val u v T_12_2 + val u v T_13_2 + val u v T_16_2 + val u v T_17_2) * f 2 + (val u v T_12_3 + val u v T_13_3 + val u v T_16_3 + val u v T_17_3) * f 3 := by simp only [add_mul]; abel
      exact hs.trans (row_lc4 e0 e1 e2 e3)
    rw [hr, ← hdeq]; ring
  have htri_6 : (Tval u v f ⟨5, by omega⟩ + Tval u v f ⟨10, by omega⟩ + Tval u v f ⟨12, by omega⟩) / det (pt u v 2) (pt u v 1) (pt u v 3) = (-1 : ℝ) * ctri ⟨6, by omega⟩ := by
    have hdne := det_ne_t213 hp hq
    have hdeq := det_eq_t213 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨5, by omega⟩ + Tval u v f ⟨10, by omega⟩ + Tval u v f ⟨12, by omega⟩) = ctri ⟨6, by omega⟩ * val u v dp_t213 := by
      rw [hT_5, hT_10, hT_12, hC_6]
      have e0 := verified _ _ row_id_6_0 u v
      have e1 := verified _ _ row_id_6_1 u v
      have e2 := verified _ _ row_id_6_2 u v
      have e3 := verified _ _ row_id_6_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      have hs : ((val u v T_5_0 * f 0 + val u v T_5_1 * f 1 + val u v T_5_2 * f 2 + val u v T_5_3 * f 3) + (val u v T_10_0 * f 0 + val u v T_10_1 * f 1 + val u v T_10_2 * f 2 + val u v T_10_3 * f 3) + (val u v T_12_0 * f 0 + val u v T_12_1 * f 1 + val u v T_12_2 * f 2 + val u v T_12_3 * f 3)) = (val u v T_5_0 + val u v T_10_0 + val u v T_12_0) * f 0 + (val u v T_5_1 + val u v T_10_1 + val u v T_12_1) * f 1 + (val u v T_5_2 + val u v T_10_2 + val u v T_12_2) * f 2 + (val u v T_5_3 + val u v T_10_3 + val u v T_12_3) * f 3 := by simp only [add_mul]; abel
      exact hs.trans (row_lc4 e0 e1 e2 e3)
    rw [hr, ← hdeq]; ring
  have htri_7 : (Tval u v f ⟨13, by omega⟩) / det (pt u v 2) (pt u v 1) (pt u v 7) = (-1 : ℝ) * ctri ⟨7, by omega⟩ := by
    have hdne := det_ne_t217 hp hq
    have hdeq := det_eq_t217 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨13, by omega⟩) = ctri ⟨7, by omega⟩ * val u v dp_t217 := by
      rw [hT_13, hC_7]
      have e0 := verified _ _ row_id_7_0 u v
      have e1 := verified _ _ row_id_7_1 u v
      have e2 := verified _ _ row_id_7_2 u v
      have e3 := verified _ _ row_id_7_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      exact row_lc4 e0 e1 e2 e3
    rw [hr, ← hdeq]; ring
  have htri_8 : (Tval u v f ⟨11, by omega⟩) / det (pt u v 2) (pt u v 1) (pt u v 8) = (-1 : ℝ) * ctri ⟨8, by omega⟩ := by
    have hdne := det_ne_t218 hp hq
    have hdeq := det_eq_t218 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨11, by omega⟩) = ctri ⟨8, by omega⟩ * val u v dp_t218 := by
      rw [hT_11, hC_8]
      have e0 := verified _ _ row_id_8_0 u v
      have e1 := verified _ _ row_id_8_1 u v
      have e2 := verified _ _ row_id_8_2 u v
      have e3 := verified _ _ row_id_8_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      exact row_lc4 e0 e1 e2 e3
    rw [hr, ← hdeq]; ring
  have htri_9 : (Tval u v f ⟨1, by omega⟩ + Tval u v f ⟨14, by omega⟩ + Tval u v f ⟨16, by omega⟩) / det (pt u v 2) (pt u v 4) (pt u v 3) = (-1 : ℝ) * ctri ⟨9, by omega⟩ := by
    have hdne := det_ne_t243 hp hq
    have hdeq := det_eq_t243 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨1, by omega⟩ + Tval u v f ⟨14, by omega⟩ + Tval u v f ⟨16, by omega⟩) = ctri ⟨9, by omega⟩ * val u v dp_t243 := by
      rw [hT_1, hT_14, hT_16, hC_9]
      have e0 := verified _ _ row_id_9_0 u v
      have e1 := verified _ _ row_id_9_1 u v
      have e2 := verified _ _ row_id_9_2 u v
      have e3 := verified _ _ row_id_9_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      have hs : ((val u v T_1_0 * f 0 + val u v T_1_1 * f 1 + val u v T_1_2 * f 2 + val u v T_1_3 * f 3) + (val u v T_14_0 * f 0 + val u v T_14_1 * f 1 + val u v T_14_2 * f 2 + val u v T_14_3 * f 3) + (val u v T_16_0 * f 0 + val u v T_16_1 * f 1 + val u v T_16_2 * f 2 + val u v T_16_3 * f 3)) = (val u v T_1_0 + val u v T_14_0 + val u v T_16_0) * f 0 + (val u v T_1_1 + val u v T_14_1 + val u v T_16_1) * f 1 + (val u v T_1_2 + val u v T_14_2 + val u v T_16_2) * f 2 + (val u v T_1_3 + val u v T_14_3 + val u v T_16_3) * f 3 := by simp only [add_mul]; abel
      exact hs.trans (row_lc4 e0 e1 e2 e3)
    rw [hr, ← hdeq]; ring
  have htri_10 : (Tval u v f ⟨2, by omega⟩ + Tval u v f ⟨17, by omega⟩) / det (pt u v 2) (pt u v 4) (pt u v 7) = (1 : ℝ) * ctri ⟨10, by omega⟩ := by
    have hdne := det_ne_t247 hp hq
    have hdeq := det_eq_t247 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨2, by omega⟩ + Tval u v f ⟨17, by omega⟩) = ctri ⟨10, by omega⟩ * val u v dp_t247 := by
      rw [hT_2, hT_17, hC_10]
      have e0 := verified _ _ row_id_10_0 u v
      have e1 := verified _ _ row_id_10_1 u v
      have e2 := verified _ _ row_id_10_2 u v
      have e3 := verified _ _ row_id_10_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      have hs : ((val u v T_2_0 * f 0 + val u v T_2_1 * f 1 + val u v T_2_2 * f 2 + val u v T_2_3 * f 3) + (val u v T_17_0 * f 0 + val u v T_17_1 * f 1 + val u v T_17_2 * f 2 + val u v T_17_3 * f 3)) = (val u v T_2_0 + val u v T_17_0) * f 0 + (val u v T_2_1 + val u v T_17_1) * f 1 + (val u v T_2_2 + val u v T_17_2) * f 2 + (val u v T_2_3 + val u v T_17_3) * f 3 := by simp only [add_mul]; abel
      exact hs.trans (row_lc4 e0 e1 e2 e3)
    rw [hr, ← hdeq]; ring
  have htri_11 : (Tval u v f ⟨0, by omega⟩ + Tval u v f ⟨15, by omega⟩) / det (pt u v 2) (pt u v 4) (pt u v 8) = (1 : ℝ) * ctri ⟨11, by omega⟩ := by
    have hdne := det_ne_t248 hp hq
    have hdeq := det_eq_t248 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨0, by omega⟩ + Tval u v f ⟨15, by omega⟩) = ctri ⟨11, by omega⟩ * val u v dp_t248 := by
      rw [hT_0, hT_15, hC_11]
      have e0 := verified _ _ row_id_11_0 u v
      have e1 := verified _ _ row_id_11_1 u v
      have e2 := verified _ _ row_id_11_2 u v
      have e3 := verified _ _ row_id_11_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      have hs : ((val u v T_0_0 * f 0 + val u v T_0_1 * f 1 + val u v T_0_2 * f 2 + val u v T_0_3 * f 3) + (val u v T_15_0 * f 0 + val u v T_15_1 * f 1 + val u v T_15_2 * f 2 + val u v T_15_3 * f 3)) = (val u v T_0_0 + val u v T_15_0) * f 0 + (val u v T_0_1 + val u v T_15_1) * f 1 + (val u v T_0_2 + val u v T_15_2) * f 2 + (val u v T_0_3 + val u v T_15_3) * f 3 := by simp only [add_mul]; abel
      exact hs.trans (row_lc4 e0 e1 e2 e3)
    rw [hr, ← hdeq]; ring
  have htri_12 : (Tval u v f ⟨8, by omega⟩) / det (pt u v 2) (pt u v 6) (pt u v 3) = (-1 : ℝ) * ctri ⟨12, by omega⟩ := by
    have hdne := det_ne_t263 hp hq
    have hdeq := det_eq_t263 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨8, by omega⟩) = ctri ⟨12, by omega⟩ * val u v dp_t263 := by
      rw [hT_8, hC_12]
      have e0 := verified _ _ row_id_12_0 u v
      have e1 := verified _ _ row_id_12_1 u v
      have e2 := verified _ _ row_id_12_2 u v
      have e3 := verified _ _ row_id_12_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      exact row_lc4 e0 e1 e2 e3
    rw [hr, ← hdeq]; ring
  have htri_13 : (Tval u v f ⟨3, by omega⟩ + Tval u v f ⟨4, by omega⟩ + Tval u v f ⟨6, by omega⟩) / det (pt u v 2) (pt u v 6) (pt u v 7) = (1 : ℝ) * ctri ⟨13, by omega⟩ := by
    have hdne := det_ne_t267 hp hq
    have hdeq := det_eq_t267 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨3, by omega⟩ + Tval u v f ⟨4, by omega⟩ + Tval u v f ⟨6, by omega⟩) = ctri ⟨13, by omega⟩ * val u v dp_t267 := by
      rw [hT_3, hT_4, hT_6, hC_13]
      have e0 := verified _ _ row_id_13_0 u v
      have e1 := verified _ _ row_id_13_1 u v
      have e2 := verified _ _ row_id_13_2 u v
      have e3 := verified _ _ row_id_13_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      have hs : ((val u v T_3_0 * f 0 + val u v T_3_1 * f 1 + val u v T_3_2 * f 2 + val u v T_3_3 * f 3) + (val u v T_4_0 * f 0 + val u v T_4_1 * f 1 + val u v T_4_2 * f 2 + val u v T_4_3 * f 3) + (val u v T_6_0 * f 0 + val u v T_6_1 * f 1 + val u v T_6_2 * f 2 + val u v T_6_3 * f 3)) = (val u v T_3_0 + val u v T_4_0 + val u v T_6_0) * f 0 + (val u v T_3_1 + val u v T_4_1 + val u v T_6_1) * f 1 + (val u v T_3_2 + val u v T_4_2 + val u v T_6_2) * f 2 + (val u v T_3_3 + val u v T_4_3 + val u v T_6_3) * f 3 := by simp only [add_mul]; abel
      exact hs.trans (row_lc4 e0 e1 e2 e3)
    rw [hr, ← hdeq]; ring
  have htri_14 : (Tval u v f ⟨7, by omega⟩ + Tval u v f ⟨9, by omega⟩) / det (pt u v 2) (pt u v 6) (pt u v 8) = (-1 : ℝ) * ctri ⟨14, by omega⟩ := by
    have hdne := det_ne_t268 hp hq
    have hdeq := det_eq_t268 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨7, by omega⟩ + Tval u v f ⟨9, by omega⟩) = ctri ⟨14, by omega⟩ * val u v dp_t268 := by
      rw [hT_7, hT_9, hC_14]
      have e0 := verified _ _ row_id_14_0 u v
      have e1 := verified _ _ row_id_14_1 u v
      have e2 := verified _ _ row_id_14_2 u v
      have e3 := verified _ _ row_id_14_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      have hs : ((val u v T_7_0 * f 0 + val u v T_7_1 * f 1 + val u v T_7_2 * f 2 + val u v T_7_3 * f 3) + (val u v T_9_0 * f 0 + val u v T_9_1 * f 1 + val u v T_9_2 * f 2 + val u v T_9_3 * f 3)) = (val u v T_7_0 + val u v T_9_0) * f 0 + (val u v T_7_1 + val u v T_9_1) * f 1 + (val u v T_7_2 + val u v T_9_2) * f 2 + (val u v T_7_3 + val u v T_9_3) * f 3 := by simp only [add_mul]; abel
      exact hs.trans (row_lc4 e0 e1 e2 e3)
    rw [hr, ← hdeq]; ring
  have htri_15 : (Tval u v f ⟨9, by omega⟩ + Tval u v f ⟨15, by omega⟩ + Tval u v f ⟨17, by omega⟩) / det (pt u v 5) (pt u v 1) (pt u v 3) = (1 : ℝ) * ctri ⟨15, by omega⟩ := by
    have hdne := det_ne_t513 hp hq
    have hdeq := det_eq_t513 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨9, by omega⟩ + Tval u v f ⟨15, by omega⟩ + Tval u v f ⟨17, by omega⟩) = ctri ⟨15, by omega⟩ * val u v dp_t513 := by
      rw [hT_9, hT_15, hT_17, hC_15]
      have e0 := verified _ _ row_id_15_0 u v
      have e1 := verified _ _ row_id_15_1 u v
      have e2 := verified _ _ row_id_15_2 u v
      have e3 := verified _ _ row_id_15_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      have hs : ((val u v T_9_0 * f 0 + val u v T_9_1 * f 1 + val u v T_9_2 * f 2 + val u v T_9_3 * f 3) + (val u v T_15_0 * f 0 + val u v T_15_1 * f 1 + val u v T_15_2 * f 2 + val u v T_15_3 * f 3) + (val u v T_17_0 * f 0 + val u v T_17_1 * f 1 + val u v T_17_2 * f 2 + val u v T_17_3 * f 3)) = (val u v T_9_0 + val u v T_15_0 + val u v T_17_0) * f 0 + (val u v T_9_1 + val u v T_15_1 + val u v T_17_1) * f 1 + (val u v T_9_2 + val u v T_15_2 + val u v T_17_2) * f 2 + (val u v T_9_3 + val u v T_15_3 + val u v T_17_3) * f 3 := by simp only [add_mul]; abel
      exact hs.trans (row_lc4 e0 e1 e2 e3)
    rw [hr, ← hdeq]; ring
  have htri_16 : (Tval u v f ⟨7, by omega⟩ + Tval u v f ⟨16, by omega⟩) / det (pt u v 5) (pt u v 1) (pt u v 7) = (-1 : ℝ) * ctri ⟨16, by omega⟩ := by
    have hdne := det_ne_t517 hp hq
    have hdeq := det_eq_t517 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨7, by omega⟩ + Tval u v f ⟨16, by omega⟩) = ctri ⟨16, by omega⟩ * val u v dp_t517 := by
      rw [hT_7, hT_16, hC_16]
      have e0 := verified _ _ row_id_16_0 u v
      have e1 := verified _ _ row_id_16_1 u v
      have e2 := verified _ _ row_id_16_2 u v
      have e3 := verified _ _ row_id_16_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      have hs : ((val u v T_7_0 * f 0 + val u v T_7_1 * f 1 + val u v T_7_2 * f 2 + val u v T_7_3 * f 3) + (val u v T_16_0 * f 0 + val u v T_16_1 * f 1 + val u v T_16_2 * f 2 + val u v T_16_3 * f 3)) = (val u v T_7_0 + val u v T_16_0) * f 0 + (val u v T_7_1 + val u v T_16_1) * f 1 + (val u v T_7_2 + val u v T_16_2) * f 2 + (val u v T_7_3 + val u v T_16_3) * f 3 := by simp only [add_mul]; abel
      exact hs.trans (row_lc4 e0 e1 e2 e3)
    rw [hr, ← hdeq]; ring
  have htri_17 : (Tval u v f ⟨6, by omega⟩ + Tval u v f ⟨8, by omega⟩ + Tval u v f ⟨14, by omega⟩) / det (pt u v 5) (pt u v 1) (pt u v 8) = (-1 : ℝ) * ctri ⟨17, by omega⟩ := by
    have hdne := det_ne_t518 hp hq
    have hdeq := det_eq_t518 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨6, by omega⟩ + Tval u v f ⟨8, by omega⟩ + Tval u v f ⟨14, by omega⟩) = ctri ⟨17, by omega⟩ * val u v dp_t518 := by
      rw [hT_6, hT_8, hT_14, hC_17]
      have e0 := verified _ _ row_id_17_0 u v
      have e1 := verified _ _ row_id_17_1 u v
      have e2 := verified _ _ row_id_17_2 u v
      have e3 := verified _ _ row_id_17_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      have hs : ((val u v T_6_0 * f 0 + val u v T_6_1 * f 1 + val u v T_6_2 * f 2 + val u v T_6_3 * f 3) + (val u v T_8_0 * f 0 + val u v T_8_1 * f 1 + val u v T_8_2 * f 2 + val u v T_8_3 * f 3) + (val u v T_14_0 * f 0 + val u v T_14_1 * f 1 + val u v T_14_2 * f 2 + val u v T_14_3 * f 3)) = (val u v T_6_0 + val u v T_8_0 + val u v T_14_0) * f 0 + (val u v T_6_1 + val u v T_8_1 + val u v T_14_1) * f 1 + (val u v T_6_2 + val u v T_8_2 + val u v T_14_2) * f 2 + (val u v T_6_3 + val u v T_8_3 + val u v T_14_3) * f 3 := by simp only [add_mul]; abel
      exact hs.trans (row_lc4 e0 e1 e2 e3)
    rw [hr, ← hdeq]; ring
  have htri_18 : (Tval u v f ⟨4, by omega⟩ + Tval u v f ⟨11, by omega⟩ + Tval u v f ⟨13, by omega⟩) / det (pt u v 5) (pt u v 4) (pt u v 3) = (-1 : ℝ) * ctri ⟨18, by omega⟩ := by
    have hdne := det_ne_t543 hp hq
    have hdeq := det_eq_t543 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨4, by omega⟩ + Tval u v f ⟨11, by omega⟩ + Tval u v f ⟨13, by omega⟩) = ctri ⟨18, by omega⟩ * val u v dp_t543 := by
      rw [hT_4, hT_11, hT_13, hC_18]
      have e0 := verified _ _ row_id_18_0 u v
      have e1 := verified _ _ row_id_18_1 u v
      have e2 := verified _ _ row_id_18_2 u v
      have e3 := verified _ _ row_id_18_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      have hs : ((val u v T_4_0 * f 0 + val u v T_4_1 * f 1 + val u v T_4_2 * f 2 + val u v T_4_3 * f 3) + (val u v T_11_0 * f 0 + val u v T_11_1 * f 1 + val u v T_11_2 * f 2 + val u v T_11_3 * f 3) + (val u v T_13_0 * f 0 + val u v T_13_1 * f 1 + val u v T_13_2 * f 2 + val u v T_13_3 * f 3)) = (val u v T_4_0 + val u v T_11_0 + val u v T_13_0) * f 0 + (val u v T_4_1 + val u v T_11_1 + val u v T_13_1) * f 1 + (val u v T_4_2 + val u v T_11_2 + val u v T_13_2) * f 2 + (val u v T_4_3 + val u v T_11_3 + val u v T_13_3) * f 3 := by simp only [add_mul]; abel
      exact hs.trans (row_lc4 e0 e1 e2 e3)
    rw [hr, ← hdeq]; ring
  have htri_19 : (Tval u v f ⟨12, by omega⟩) / det (pt u v 5) (pt u v 4) (pt u v 7) = (1 : ℝ) * ctri ⟨19, by omega⟩ := by
    have hdne := det_ne_t547 hp hq
    have hdeq := det_eq_t547 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨12, by omega⟩) = ctri ⟨19, by omega⟩ * val u v dp_t547 := by
      rw [hT_12, hC_19]
      have e0 := verified _ _ row_id_19_0 u v
      have e1 := verified _ _ row_id_19_1 u v
      have e2 := verified _ _ row_id_19_2 u v
      have e3 := verified _ _ row_id_19_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      exact row_lc4 e0 e1 e2 e3
    rw [hr, ← hdeq]; ring
  have htri_20 : (Tval u v f ⟨3, by omega⟩ + Tval u v f ⟨10, by omega⟩) / det (pt u v 5) (pt u v 4) (pt u v 8) = (1 : ℝ) * ctri ⟨20, by omega⟩ := by
    have hdne := det_ne_t548 hp hq
    have hdeq := det_eq_t548 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨3, by omega⟩ + Tval u v f ⟨10, by omega⟩) = ctri ⟨20, by omega⟩ * val u v dp_t548 := by
      rw [hT_3, hT_10, hC_20]
      have e0 := verified _ _ row_id_20_0 u v
      have e1 := verified _ _ row_id_20_1 u v
      have e2 := verified _ _ row_id_20_2 u v
      have e3 := verified _ _ row_id_20_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      have hs : ((val u v T_3_0 * f 0 + val u v T_3_1 * f 1 + val u v T_3_2 * f 2 + val u v T_3_3 * f 3) + (val u v T_10_0 * f 0 + val u v T_10_1 * f 1 + val u v T_10_2 * f 2 + val u v T_10_3 * f 3)) = (val u v T_3_0 + val u v T_10_0) * f 0 + (val u v T_3_1 + val u v T_10_1) * f 1 + (val u v T_3_2 + val u v T_10_2) * f 2 + (val u v T_3_3 + val u v T_10_3) * f 3 := by simp only [add_mul]; abel
      exact hs.trans (row_lc4 e0 e1 e2 e3)
    rw [hr, ← hdeq]; ring
  have htri_21 : (Tval u v f ⟨2, by omega⟩) / det (pt u v 5) (pt u v 6) (pt u v 3) = (1 : ℝ) * ctri ⟨21, by omega⟩ := by
    have hdne := det_ne_t563 hp hq
    have hdeq := det_eq_t563 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨2, by omega⟩) = ctri ⟨21, by omega⟩ * val u v dp_t563 := by
      rw [hT_2, hC_21]
      have e0 := verified _ _ row_id_21_0 u v
      have e1 := verified _ _ row_id_21_1 u v
      have e2 := verified _ _ row_id_21_2 u v
      have e3 := verified _ _ row_id_21_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      exact row_lc4 e0 e1 e2 e3
    rw [hr, ← hdeq]; ring
  have htri_22 : (Tval u v f ⟨0, by omega⟩ + Tval u v f ⟨1, by omega⟩) / det (pt u v 5) (pt u v 6) (pt u v 7) = (1 : ℝ) * ctri ⟨22, by omega⟩ := by
    have hdne := det_ne_t567 hp hq
    have hdeq := det_eq_t567 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨0, by omega⟩ + Tval u v f ⟨1, by omega⟩) = ctri ⟨22, by omega⟩ * val u v dp_t567 := by
      rw [hT_0, hT_1, hC_22]
      have e0 := verified _ _ row_id_22_0 u v
      have e1 := verified _ _ row_id_22_1 u v
      have e2 := verified _ _ row_id_22_2 u v
      have e3 := verified _ _ row_id_22_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      have hs : ((val u v T_0_0 * f 0 + val u v T_0_1 * f 1 + val u v T_0_2 * f 2 + val u v T_0_3 * f 3) + (val u v T_1_0 * f 0 + val u v T_1_1 * f 1 + val u v T_1_2 * f 2 + val u v T_1_3 * f 3)) = (val u v T_0_0 + val u v T_1_0) * f 0 + (val u v T_0_1 + val u v T_1_1) * f 1 + (val u v T_0_2 + val u v T_1_2) * f 2 + (val u v T_0_3 + val u v T_1_3) * f 3 := by simp only [add_mul]; abel
      exact hs.trans (row_lc4 e0 e1 e2 e3)
    rw [hr, ← hdeq]; ring
  have htri_23 : (Tval u v f ⟨5, by omega⟩) / det (pt u v 5) (pt u v 6) (pt u v 8) = (-1 : ℝ) * ctri ⟨23, by omega⟩ := by
    have hdne := det_ne_t568 hp hq
    have hdeq := det_eq_t568 u v
    rw [div_eq_iff hdne]
    have hr : (Tval u v f ⟨5, by omega⟩) = ctri ⟨23, by omega⟩ * val u v dp_t568 := by
      rw [hT_5, hC_23]
      have e0 := verified _ _ row_id_23_0 u v
      have e1 := verified _ _ row_id_23_1 u v
      have e2 := verified _ _ row_id_23_2 u v
      have e3 := verified _ _ row_id_23_3 u v
      simp only [plus_apply, times_apply] at e0 e1 e2 e3
      exact row_lc4 e0 e1 e2 e3
    rw [hr, ← hdeq]; ring
  have hgroup : (∑ j : Fin 18, ∑ i : Fin 3, (Tval u v f j / det (uTab u v j i) (vTab u v j i) (wTab u v j i)) * circulation G (uTab u v j i) (vTab u v j i) (wTab u v j i)) =
      ((1 : ℝ) * ctri ⟨0, by omega⟩) * circulation G (pt u v 0) (pt u v 1) (pt u v 3) + ((1 : ℝ) * ctri ⟨1, by omega⟩) * circulation G (pt u v 0) (pt u v 1) (pt u v 8) + ((-1 : ℝ) * ctri ⟨2, by omega⟩) * circulation G (pt u v 0) (pt u v 4) (pt u v 3) + ((-1 : ℝ) * ctri ⟨3, by omega⟩) * circulation G (pt u v 0) (pt u v 4) (pt u v 7) + ((-1 : ℝ) * ctri ⟨4, by omega⟩) * circulation G (pt u v 0) (pt u v 6) (pt u v 7) + ((1 : ℝ) * ctri ⟨5, by omega⟩) * circulation G (pt u v 0) (pt u v 6) (pt u v 8) + ((-1 : ℝ) * ctri ⟨6, by omega⟩) * circulation G (pt u v 2) (pt u v 1) (pt u v 3) + ((-1 : ℝ) * ctri ⟨7, by omega⟩) * circulation G (pt u v 2) (pt u v 1) (pt u v 7) + ((-1 : ℝ) * ctri ⟨8, by omega⟩) * circulation G (pt u v 2) (pt u v 1) (pt u v 8) + ((-1 : ℝ) * ctri ⟨9, by omega⟩) * circulation G (pt u v 2) (pt u v 4) (pt u v 3) + ((1 : ℝ) * ctri ⟨10, by omega⟩) * circulation G (pt u v 2) (pt u v 4) (pt u v 7) + ((1 : ℝ) * ctri ⟨11, by omega⟩) * circulation G (pt u v 2) (pt u v 4) (pt u v 8) + ((-1 : ℝ) * ctri ⟨12, by omega⟩) * circulation G (pt u v 2) (pt u v 6) (pt u v 3) + ((1 : ℝ) * ctri ⟨13, by omega⟩) * circulation G (pt u v 2) (pt u v 6) (pt u v 7) + ((-1 : ℝ) * ctri ⟨14, by omega⟩) * circulation G (pt u v 2) (pt u v 6) (pt u v 8) + ((1 : ℝ) * ctri ⟨15, by omega⟩) * circulation G (pt u v 5) (pt u v 1) (pt u v 3) + ((-1 : ℝ) * ctri ⟨16, by omega⟩) * circulation G (pt u v 5) (pt u v 1) (pt u v 7) + ((-1 : ℝ) * ctri ⟨17, by omega⟩) * circulation G (pt u v 5) (pt u v 1) (pt u v 8) + ((-1 : ℝ) * ctri ⟨18, by omega⟩) * circulation G (pt u v 5) (pt u v 4) (pt u v 3) + ((1 : ℝ) * ctri ⟨19, by omega⟩) * circulation G (pt u v 5) (pt u v 4) (pt u v 7) + ((1 : ℝ) * ctri ⟨20, by omega⟩) * circulation G (pt u v 5) (pt u v 4) (pt u v 8) + ((1 : ℝ) * ctri ⟨21, by omega⟩) * circulation G (pt u v 5) (pt u v 6) (pt u v 3) + ((1 : ℝ) * ctri ⟨22, by omega⟩) * circulation G (pt u v 5) (pt u v 6) (pt u v 7) + ((-1 : ℝ) * ctri ⟨23, by omega⟩) * circulation G (pt u v 5) (pt u v 6) (pt u v 8) := by
    have hexp : (∑ j : Fin 18, ∑ i : Fin 3, (Tval u v f j / det (uTab u v j i) (vTab u v j i) (wTab u v j i)) * circulation G (uTab u v j i) (vTab u v j i) (wTab u v j i)) =
        (Tval u v f ⟨0, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 3)) * circulation G (pt u v 0) (pt u v 1) (pt u v 3) + (Tval u v f ⟨0, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 8)) * circulation G (pt u v 2) (pt u v 4) (pt u v 8) + (Tval u v f ⟨0, by omega⟩ / det (pt u v 5) (pt u v 6) (pt u v 7)) * circulation G (pt u v 5) (pt u v 6) (pt u v 7) + (Tval u v f ⟨1, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 8)) * circulation G (pt u v 0) (pt u v 1) (pt u v 8) + (Tval u v f ⟨1, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 3)) * circulation G (pt u v 2) (pt u v 4) (pt u v 3) + (Tval u v f ⟨1, by omega⟩ / det (pt u v 5) (pt u v 6) (pt u v 7)) * circulation G (pt u v 5) (pt u v 6) (pt u v 7) + (Tval u v f ⟨2, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 8)) * circulation G (pt u v 0) (pt u v 1) (pt u v 8) + (Tval u v f ⟨2, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 7)) * circulation G (pt u v 2) (pt u v 4) (pt u v 7) + (Tval u v f ⟨2, by omega⟩ / det (pt u v 5) (pt u v 6) (pt u v 3)) * circulation G (pt u v 5) (pt u v 6) (pt u v 3) + (Tval u v f ⟨3, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 3)) * circulation G (pt u v 0) (pt u v 1) (pt u v 3) + (Tval u v f ⟨3, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 7)) * circulation G (pt u v 2) (pt u v 6) (pt u v 7) + (Tval u v f ⟨3, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 8)) * circulation G (pt u v 5) (pt u v 4) (pt u v 8) + (Tval u v f ⟨4, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 8)) * circulation G (pt u v 0) (pt u v 1) (pt u v 8) + (Tval u v f ⟨4, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 7)) * circulation G (pt u v 2) (pt u v 6) (pt u v 7) + (Tval u v f ⟨4, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 3)) * circulation G (pt u v 5) (pt u v 4) (pt u v 3) + (Tval u v f ⟨5, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 7)) * circulation G (pt u v 0) (pt u v 4) (pt u v 7) + (Tval u v f ⟨5, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 3)) * circulation G (pt u v 2) (pt u v 1) (pt u v 3) + (Tval u v f ⟨5, by omega⟩ / det (pt u v 5) (pt u v 6) (pt u v 8)) * circulation G (pt u v 5) (pt u v 6) (pt u v 8) + (Tval u v f ⟨6, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 3)) * circulation G (pt u v 0) (pt u v 4) (pt u v 3) + (Tval u v f ⟨6, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 7)) * circulation G (pt u v 2) (pt u v 6) (pt u v 7) + (Tval u v f ⟨6, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 8)) * circulation G (pt u v 5) (pt u v 1) (pt u v 8) + (Tval u v f ⟨7, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 3)) * circulation G (pt u v 0) (pt u v 4) (pt u v 3) + (Tval u v f ⟨7, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 8)) * circulation G (pt u v 2) (pt u v 6) (pt u v 8) + (Tval u v f ⟨7, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 7)) * circulation G (pt u v 5) (pt u v 1) (pt u v 7) + (Tval u v f ⟨8, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 7)) * circulation G (pt u v 0) (pt u v 4) (pt u v 7) + (Tval u v f ⟨8, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 3)) * circulation G (pt u v 2) (pt u v 6) (pt u v 3) + (Tval u v f ⟨8, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 8)) * circulation G (pt u v 5) (pt u v 1) (pt u v 8) + (Tval u v f ⟨9, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 7)) * circulation G (pt u v 0) (pt u v 4) (pt u v 7) + (Tval u v f ⟨9, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 8)) * circulation G (pt u v 2) (pt u v 6) (pt u v 8) + (Tval u v f ⟨9, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 3)) * circulation G (pt u v 5) (pt u v 1) (pt u v 3) + (Tval u v f ⟨10, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 7)) * circulation G (pt u v 0) (pt u v 6) (pt u v 7) + (Tval u v f ⟨10, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 3)) * circulation G (pt u v 2) (pt u v 1) (pt u v 3) + (Tval u v f ⟨10, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 8)) * circulation G (pt u v 5) (pt u v 4) (pt u v 8) + (Tval u v f ⟨11, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 7)) * circulation G (pt u v 0) (pt u v 6) (pt u v 7) + (Tval u v f ⟨11, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 8)) * circulation G (pt u v 2) (pt u v 1) (pt u v 8) + (Tval u v f ⟨11, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 3)) * circulation G (pt u v 5) (pt u v 4) (pt u v 3) + (Tval u v f ⟨12, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 8)) * circulation G (pt u v 0) (pt u v 6) (pt u v 8) + (Tval u v f ⟨12, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 3)) * circulation G (pt u v 2) (pt u v 1) (pt u v 3) + (Tval u v f ⟨12, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 7)) * circulation G (pt u v 5) (pt u v 4) (pt u v 7) + (Tval u v f ⟨13, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 8)) * circulation G (pt u v 0) (pt u v 6) (pt u v 8) + (Tval u v f ⟨13, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 7)) * circulation G (pt u v 2) (pt u v 1) (pt u v 7) + (Tval u v f ⟨13, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 3)) * circulation G (pt u v 5) (pt u v 4) (pt u v 3) + (Tval u v f ⟨14, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 7)) * circulation G (pt u v 0) (pt u v 6) (pt u v 7) + (Tval u v f ⟨14, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 3)) * circulation G (pt u v 2) (pt u v 4) (pt u v 3) + (Tval u v f ⟨14, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 8)) * circulation G (pt u v 5) (pt u v 1) (pt u v 8) + (Tval u v f ⟨15, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 7)) * circulation G (pt u v 0) (pt u v 6) (pt u v 7) + (Tval u v f ⟨15, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 8)) * circulation G (pt u v 2) (pt u v 4) (pt u v 8) + (Tval u v f ⟨15, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 3)) * circulation G (pt u v 5) (pt u v 1) (pt u v 3) + (Tval u v f ⟨16, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 8)) * circulation G (pt u v 0) (pt u v 6) (pt u v 8) + (Tval u v f ⟨16, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 3)) * circulation G (pt u v 2) (pt u v 4) (pt u v 3) + (Tval u v f ⟨16, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 7)) * circulation G (pt u v 5) (pt u v 1) (pt u v 7) + (Tval u v f ⟨17, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 8)) * circulation G (pt u v 0) (pt u v 6) (pt u v 8) + (Tval u v f ⟨17, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 7)) * circulation G (pt u v 2) (pt u v 4) (pt u v 7) + (Tval u v f ⟨17, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 3)) * circulation G (pt u v 5) (pt u v 1) (pt u v 3) := by
      rw [show (Finset.univ : Finset (Fin 18)) = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩, ⟨11, by omega⟩, ⟨12, by omega⟩, ⟨13, by omega⟩, ⟨14, by omega⟩, ⟨15, by omega⟩, ⟨16, by omega⟩, ⟨17, by omega⟩} by ext x; fin_cases x <;> simp]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Fin.mk.injEq, Nat.reduceEqDiff, or_self, or_false, false_or, not_false_eq_true, Fin.sum_univ_three, uTab, vTab, wTab, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
      abel
    rw [hexp]
    have hg_0 : (Tval u v f ⟨0, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 3)) * circulation G (pt u v 0) (pt u v 1) (pt u v 3) + (Tval u v f ⟨3, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 3)) * circulation G (pt u v 0) (pt u v 1) (pt u v 3) = ((1 : ℝ) * ctri ⟨0, by omega⟩) * circulation G (pt u v 0) (pt u v 1) (pt u v 3) := by
      have hs : Tval u v f ⟨0, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 3) + Tval u v f ⟨3, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 3) = (Tval u v f ⟨0, by omega⟩ + Tval u v f ⟨3, by omega⟩) / det (pt u v 0) (pt u v 1) (pt u v 3) := by simp only [add_div]
      rw [← htri_0, ← hs]; simp only [add_mul]
    have hg_1 : (Tval u v f ⟨1, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 8)) * circulation G (pt u v 0) (pt u v 1) (pt u v 8) + (Tval u v f ⟨2, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 8)) * circulation G (pt u v 0) (pt u v 1) (pt u v 8) + (Tval u v f ⟨4, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 8)) * circulation G (pt u v 0) (pt u v 1) (pt u v 8) = ((1 : ℝ) * ctri ⟨1, by omega⟩) * circulation G (pt u v 0) (pt u v 1) (pt u v 8) := by
      have hs : Tval u v f ⟨1, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 8) + Tval u v f ⟨2, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 8) + Tval u v f ⟨4, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 8) = (Tval u v f ⟨1, by omega⟩ + Tval u v f ⟨2, by omega⟩ + Tval u v f ⟨4, by omega⟩) / det (pt u v 0) (pt u v 1) (pt u v 8) := by simp only [add_div]
      rw [← htri_1, ← hs]; simp only [add_mul]
    have hg_2 : (Tval u v f ⟨6, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 3)) * circulation G (pt u v 0) (pt u v 4) (pt u v 3) + (Tval u v f ⟨7, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 3)) * circulation G (pt u v 0) (pt u v 4) (pt u v 3) = ((-1 : ℝ) * ctri ⟨2, by omega⟩) * circulation G (pt u v 0) (pt u v 4) (pt u v 3) := by
      have hs : Tval u v f ⟨6, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 3) + Tval u v f ⟨7, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 3) = (Tval u v f ⟨6, by omega⟩ + Tval u v f ⟨7, by omega⟩) / det (pt u v 0) (pt u v 4) (pt u v 3) := by simp only [add_div]
      rw [← htri_2, ← hs]; simp only [add_mul]
    have hg_3 : (Tval u v f ⟨5, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 7)) * circulation G (pt u v 0) (pt u v 4) (pt u v 7) + (Tval u v f ⟨8, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 7)) * circulation G (pt u v 0) (pt u v 4) (pt u v 7) + (Tval u v f ⟨9, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 7)) * circulation G (pt u v 0) (pt u v 4) (pt u v 7) = ((-1 : ℝ) * ctri ⟨3, by omega⟩) * circulation G (pt u v 0) (pt u v 4) (pt u v 7) := by
      have hs : Tval u v f ⟨5, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 7) + Tval u v f ⟨8, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 7) + Tval u v f ⟨9, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 7) = (Tval u v f ⟨5, by omega⟩ + Tval u v f ⟨8, by omega⟩ + Tval u v f ⟨9, by omega⟩) / det (pt u v 0) (pt u v 4) (pt u v 7) := by simp only [add_div]
      rw [← htri_3, ← hs]; simp only [add_mul]
    have hg_4 : (Tval u v f ⟨10, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 7)) * circulation G (pt u v 0) (pt u v 6) (pt u v 7) + (Tval u v f ⟨11, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 7)) * circulation G (pt u v 0) (pt u v 6) (pt u v 7) + (Tval u v f ⟨14, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 7)) * circulation G (pt u v 0) (pt u v 6) (pt u v 7) + (Tval u v f ⟨15, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 7)) * circulation G (pt u v 0) (pt u v 6) (pt u v 7) = ((-1 : ℝ) * ctri ⟨4, by omega⟩) * circulation G (pt u v 0) (pt u v 6) (pt u v 7) := by
      have hs : Tval u v f ⟨10, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 7) + Tval u v f ⟨11, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 7) + Tval u v f ⟨14, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 7) + Tval u v f ⟨15, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 7) = (Tval u v f ⟨10, by omega⟩ + Tval u v f ⟨11, by omega⟩ + Tval u v f ⟨14, by omega⟩ + Tval u v f ⟨15, by omega⟩) / det (pt u v 0) (pt u v 6) (pt u v 7) := by simp only [add_div]
      rw [← htri_4, ← hs]; simp only [add_mul]
    have hg_5 : (Tval u v f ⟨12, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 8)) * circulation G (pt u v 0) (pt u v 6) (pt u v 8) + (Tval u v f ⟨13, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 8)) * circulation G (pt u v 0) (pt u v 6) (pt u v 8) + (Tval u v f ⟨16, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 8)) * circulation G (pt u v 0) (pt u v 6) (pt u v 8) + (Tval u v f ⟨17, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 8)) * circulation G (pt u v 0) (pt u v 6) (pt u v 8) = ((1 : ℝ) * ctri ⟨5, by omega⟩) * circulation G (pt u v 0) (pt u v 6) (pt u v 8) := by
      have hs : Tval u v f ⟨12, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 8) + Tval u v f ⟨13, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 8) + Tval u v f ⟨16, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 8) + Tval u v f ⟨17, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 8) = (Tval u v f ⟨12, by omega⟩ + Tval u v f ⟨13, by omega⟩ + Tval u v f ⟨16, by omega⟩ + Tval u v f ⟨17, by omega⟩) / det (pt u v 0) (pt u v 6) (pt u v 8) := by simp only [add_div]
      rw [← htri_5, ← hs]; simp only [add_mul]
    have hg_6 : (Tval u v f ⟨5, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 3)) * circulation G (pt u v 2) (pt u v 1) (pt u v 3) + (Tval u v f ⟨10, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 3)) * circulation G (pt u v 2) (pt u v 1) (pt u v 3) + (Tval u v f ⟨12, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 3)) * circulation G (pt u v 2) (pt u v 1) (pt u v 3) = ((-1 : ℝ) * ctri ⟨6, by omega⟩) * circulation G (pt u v 2) (pt u v 1) (pt u v 3) := by
      have hs : Tval u v f ⟨5, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 3) + Tval u v f ⟨10, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 3) + Tval u v f ⟨12, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 3) = (Tval u v f ⟨5, by omega⟩ + Tval u v f ⟨10, by omega⟩ + Tval u v f ⟨12, by omega⟩) / det (pt u v 2) (pt u v 1) (pt u v 3) := by simp only [add_div]
      rw [← htri_6, ← hs]; simp only [add_mul]
    have hg_7 : (Tval u v f ⟨13, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 7)) * circulation G (pt u v 2) (pt u v 1) (pt u v 7) = ((-1 : ℝ) * ctri ⟨7, by omega⟩) * circulation G (pt u v 2) (pt u v 1) (pt u v 7) := by
      rw [← htri_7]
    have hg_8 : (Tval u v f ⟨11, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 8)) * circulation G (pt u v 2) (pt u v 1) (pt u v 8) = ((-1 : ℝ) * ctri ⟨8, by omega⟩) * circulation G (pt u v 2) (pt u v 1) (pt u v 8) := by
      rw [← htri_8]
    have hg_9 : (Tval u v f ⟨1, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 3)) * circulation G (pt u v 2) (pt u v 4) (pt u v 3) + (Tval u v f ⟨14, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 3)) * circulation G (pt u v 2) (pt u v 4) (pt u v 3) + (Tval u v f ⟨16, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 3)) * circulation G (pt u v 2) (pt u v 4) (pt u v 3) = ((-1 : ℝ) * ctri ⟨9, by omega⟩) * circulation G (pt u v 2) (pt u v 4) (pt u v 3) := by
      have hs : Tval u v f ⟨1, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 3) + Tval u v f ⟨14, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 3) + Tval u v f ⟨16, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 3) = (Tval u v f ⟨1, by omega⟩ + Tval u v f ⟨14, by omega⟩ + Tval u v f ⟨16, by omega⟩) / det (pt u v 2) (pt u v 4) (pt u v 3) := by simp only [add_div]
      rw [← htri_9, ← hs]; simp only [add_mul]
    have hg_10 : (Tval u v f ⟨2, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 7)) * circulation G (pt u v 2) (pt u v 4) (pt u v 7) + (Tval u v f ⟨17, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 7)) * circulation G (pt u v 2) (pt u v 4) (pt u v 7) = ((1 : ℝ) * ctri ⟨10, by omega⟩) * circulation G (pt u v 2) (pt u v 4) (pt u v 7) := by
      have hs : Tval u v f ⟨2, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 7) + Tval u v f ⟨17, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 7) = (Tval u v f ⟨2, by omega⟩ + Tval u v f ⟨17, by omega⟩) / det (pt u v 2) (pt u v 4) (pt u v 7) := by simp only [add_div]
      rw [← htri_10, ← hs]; simp only [add_mul]
    have hg_11 : (Tval u v f ⟨0, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 8)) * circulation G (pt u v 2) (pt u v 4) (pt u v 8) + (Tval u v f ⟨15, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 8)) * circulation G (pt u v 2) (pt u v 4) (pt u v 8) = ((1 : ℝ) * ctri ⟨11, by omega⟩) * circulation G (pt u v 2) (pt u v 4) (pt u v 8) := by
      have hs : Tval u v f ⟨0, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 8) + Tval u v f ⟨15, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 8) = (Tval u v f ⟨0, by omega⟩ + Tval u v f ⟨15, by omega⟩) / det (pt u v 2) (pt u v 4) (pt u v 8) := by simp only [add_div]
      rw [← htri_11, ← hs]; simp only [add_mul]
    have hg_12 : (Tval u v f ⟨8, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 3)) * circulation G (pt u v 2) (pt u v 6) (pt u v 3) = ((-1 : ℝ) * ctri ⟨12, by omega⟩) * circulation G (pt u v 2) (pt u v 6) (pt u v 3) := by
      rw [← htri_12]
    have hg_13 : (Tval u v f ⟨3, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 7)) * circulation G (pt u v 2) (pt u v 6) (pt u v 7) + (Tval u v f ⟨4, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 7)) * circulation G (pt u v 2) (pt u v 6) (pt u v 7) + (Tval u v f ⟨6, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 7)) * circulation G (pt u v 2) (pt u v 6) (pt u v 7) = ((1 : ℝ) * ctri ⟨13, by omega⟩) * circulation G (pt u v 2) (pt u v 6) (pt u v 7) := by
      have hs : Tval u v f ⟨3, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 7) + Tval u v f ⟨4, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 7) + Tval u v f ⟨6, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 7) = (Tval u v f ⟨3, by omega⟩ + Tval u v f ⟨4, by omega⟩ + Tval u v f ⟨6, by omega⟩) / det (pt u v 2) (pt u v 6) (pt u v 7) := by simp only [add_div]
      rw [← htri_13, ← hs]; simp only [add_mul]
    have hg_14 : (Tval u v f ⟨7, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 8)) * circulation G (pt u v 2) (pt u v 6) (pt u v 8) + (Tval u v f ⟨9, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 8)) * circulation G (pt u v 2) (pt u v 6) (pt u v 8) = ((-1 : ℝ) * ctri ⟨14, by omega⟩) * circulation G (pt u v 2) (pt u v 6) (pt u v 8) := by
      have hs : Tval u v f ⟨7, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 8) + Tval u v f ⟨9, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 8) = (Tval u v f ⟨7, by omega⟩ + Tval u v f ⟨9, by omega⟩) / det (pt u v 2) (pt u v 6) (pt u v 8) := by simp only [add_div]
      rw [← htri_14, ← hs]; simp only [add_mul]
    have hg_15 : (Tval u v f ⟨9, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 3)) * circulation G (pt u v 5) (pt u v 1) (pt u v 3) + (Tval u v f ⟨15, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 3)) * circulation G (pt u v 5) (pt u v 1) (pt u v 3) + (Tval u v f ⟨17, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 3)) * circulation G (pt u v 5) (pt u v 1) (pt u v 3) = ((1 : ℝ) * ctri ⟨15, by omega⟩) * circulation G (pt u v 5) (pt u v 1) (pt u v 3) := by
      have hs : Tval u v f ⟨9, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 3) + Tval u v f ⟨15, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 3) + Tval u v f ⟨17, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 3) = (Tval u v f ⟨9, by omega⟩ + Tval u v f ⟨15, by omega⟩ + Tval u v f ⟨17, by omega⟩) / det (pt u v 5) (pt u v 1) (pt u v 3) := by simp only [add_div]
      rw [← htri_15, ← hs]; simp only [add_mul]
    have hg_16 : (Tval u v f ⟨7, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 7)) * circulation G (pt u v 5) (pt u v 1) (pt u v 7) + (Tval u v f ⟨16, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 7)) * circulation G (pt u v 5) (pt u v 1) (pt u v 7) = ((-1 : ℝ) * ctri ⟨16, by omega⟩) * circulation G (pt u v 5) (pt u v 1) (pt u v 7) := by
      have hs : Tval u v f ⟨7, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 7) + Tval u v f ⟨16, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 7) = (Tval u v f ⟨7, by omega⟩ + Tval u v f ⟨16, by omega⟩) / det (pt u v 5) (pt u v 1) (pt u v 7) := by simp only [add_div]
      rw [← htri_16, ← hs]; simp only [add_mul]
    have hg_17 : (Tval u v f ⟨6, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 8)) * circulation G (pt u v 5) (pt u v 1) (pt u v 8) + (Tval u v f ⟨8, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 8)) * circulation G (pt u v 5) (pt u v 1) (pt u v 8) + (Tval u v f ⟨14, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 8)) * circulation G (pt u v 5) (pt u v 1) (pt u v 8) = ((-1 : ℝ) * ctri ⟨17, by omega⟩) * circulation G (pt u v 5) (pt u v 1) (pt u v 8) := by
      have hs : Tval u v f ⟨6, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 8) + Tval u v f ⟨8, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 8) + Tval u v f ⟨14, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 8) = (Tval u v f ⟨6, by omega⟩ + Tval u v f ⟨8, by omega⟩ + Tval u v f ⟨14, by omega⟩) / det (pt u v 5) (pt u v 1) (pt u v 8) := by simp only [add_div]
      rw [← htri_17, ← hs]; simp only [add_mul]
    have hg_18 : (Tval u v f ⟨4, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 3)) * circulation G (pt u v 5) (pt u v 4) (pt u v 3) + (Tval u v f ⟨11, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 3)) * circulation G (pt u v 5) (pt u v 4) (pt u v 3) + (Tval u v f ⟨13, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 3)) * circulation G (pt u v 5) (pt u v 4) (pt u v 3) = ((-1 : ℝ) * ctri ⟨18, by omega⟩) * circulation G (pt u v 5) (pt u v 4) (pt u v 3) := by
      have hs : Tval u v f ⟨4, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 3) + Tval u v f ⟨11, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 3) + Tval u v f ⟨13, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 3) = (Tval u v f ⟨4, by omega⟩ + Tval u v f ⟨11, by omega⟩ + Tval u v f ⟨13, by omega⟩) / det (pt u v 5) (pt u v 4) (pt u v 3) := by simp only [add_div]
      rw [← htri_18, ← hs]; simp only [add_mul]
    have hg_19 : (Tval u v f ⟨12, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 7)) * circulation G (pt u v 5) (pt u v 4) (pt u v 7) = ((1 : ℝ) * ctri ⟨19, by omega⟩) * circulation G (pt u v 5) (pt u v 4) (pt u v 7) := by
      rw [← htri_19]
    have hg_20 : (Tval u v f ⟨3, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 8)) * circulation G (pt u v 5) (pt u v 4) (pt u v 8) + (Tval u v f ⟨10, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 8)) * circulation G (pt u v 5) (pt u v 4) (pt u v 8) = ((1 : ℝ) * ctri ⟨20, by omega⟩) * circulation G (pt u v 5) (pt u v 4) (pt u v 8) := by
      have hs : Tval u v f ⟨3, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 8) + Tval u v f ⟨10, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 8) = (Tval u v f ⟨3, by omega⟩ + Tval u v f ⟨10, by omega⟩) / det (pt u v 5) (pt u v 4) (pt u v 8) := by simp only [add_div]
      rw [← htri_20, ← hs]; simp only [add_mul]
    have hg_21 : (Tval u v f ⟨2, by omega⟩ / det (pt u v 5) (pt u v 6) (pt u v 3)) * circulation G (pt u v 5) (pt u v 6) (pt u v 3) = ((1 : ℝ) * ctri ⟨21, by omega⟩) * circulation G (pt u v 5) (pt u v 6) (pt u v 3) := by
      rw [← htri_21]
    have hg_22 : (Tval u v f ⟨0, by omega⟩ / det (pt u v 5) (pt u v 6) (pt u v 7)) * circulation G (pt u v 5) (pt u v 6) (pt u v 7) + (Tval u v f ⟨1, by omega⟩ / det (pt u v 5) (pt u v 6) (pt u v 7)) * circulation G (pt u v 5) (pt u v 6) (pt u v 7) = ((1 : ℝ) * ctri ⟨22, by omega⟩) * circulation G (pt u v 5) (pt u v 6) (pt u v 7) := by
      have hs : Tval u v f ⟨0, by omega⟩ / det (pt u v 5) (pt u v 6) (pt u v 7) + Tval u v f ⟨1, by omega⟩ / det (pt u v 5) (pt u v 6) (pt u v 7) = (Tval u v f ⟨0, by omega⟩ + Tval u v f ⟨1, by omega⟩) / det (pt u v 5) (pt u v 6) (pt u v 7) := by simp only [add_div]
      rw [← htri_22, ← hs]; simp only [add_mul]
    have hg_23 : (Tval u v f ⟨5, by omega⟩ / det (pt u v 5) (pt u v 6) (pt u v 8)) * circulation G (pt u v 5) (pt u v 6) (pt u v 8) = ((-1 : ℝ) * ctri ⟨23, by omega⟩) * circulation G (pt u v 5) (pt u v 6) (pt u v 8) := by
      rw [← htri_23]
    have hrearr : (Tval u v f ⟨0, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 3)) * circulation G (pt u v 0) (pt u v 1) (pt u v 3) + (Tval u v f ⟨0, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 8)) * circulation G (pt u v 2) (pt u v 4) (pt u v 8) + (Tval u v f ⟨0, by omega⟩ / det (pt u v 5) (pt u v 6) (pt u v 7)) * circulation G (pt u v 5) (pt u v 6) (pt u v 7) + (Tval u v f ⟨1, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 8)) * circulation G (pt u v 0) (pt u v 1) (pt u v 8) + (Tval u v f ⟨1, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 3)) * circulation G (pt u v 2) (pt u v 4) (pt u v 3) + (Tval u v f ⟨1, by omega⟩ / det (pt u v 5) (pt u v 6) (pt u v 7)) * circulation G (pt u v 5) (pt u v 6) (pt u v 7) + (Tval u v f ⟨2, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 8)) * circulation G (pt u v 0) (pt u v 1) (pt u v 8) + (Tval u v f ⟨2, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 7)) * circulation G (pt u v 2) (pt u v 4) (pt u v 7) + (Tval u v f ⟨2, by omega⟩ / det (pt u v 5) (pt u v 6) (pt u v 3)) * circulation G (pt u v 5) (pt u v 6) (pt u v 3) + (Tval u v f ⟨3, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 3)) * circulation G (pt u v 0) (pt u v 1) (pt u v 3) + (Tval u v f ⟨3, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 7)) * circulation G (pt u v 2) (pt u v 6) (pt u v 7) + (Tval u v f ⟨3, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 8)) * circulation G (pt u v 5) (pt u v 4) (pt u v 8) + (Tval u v f ⟨4, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 8)) * circulation G (pt u v 0) (pt u v 1) (pt u v 8) + (Tval u v f ⟨4, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 7)) * circulation G (pt u v 2) (pt u v 6) (pt u v 7) + (Tval u v f ⟨4, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 3)) * circulation G (pt u v 5) (pt u v 4) (pt u v 3) + (Tval u v f ⟨5, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 7)) * circulation G (pt u v 0) (pt u v 4) (pt u v 7) + (Tval u v f ⟨5, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 3)) * circulation G (pt u v 2) (pt u v 1) (pt u v 3) + (Tval u v f ⟨5, by omega⟩ / det (pt u v 5) (pt u v 6) (pt u v 8)) * circulation G (pt u v 5) (pt u v 6) (pt u v 8) + (Tval u v f ⟨6, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 3)) * circulation G (pt u v 0) (pt u v 4) (pt u v 3) + (Tval u v f ⟨6, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 7)) * circulation G (pt u v 2) (pt u v 6) (pt u v 7) + (Tval u v f ⟨6, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 8)) * circulation G (pt u v 5) (pt u v 1) (pt u v 8) + (Tval u v f ⟨7, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 3)) * circulation G (pt u v 0) (pt u v 4) (pt u v 3) + (Tval u v f ⟨7, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 8)) * circulation G (pt u v 2) (pt u v 6) (pt u v 8) + (Tval u v f ⟨7, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 7)) * circulation G (pt u v 5) (pt u v 1) (pt u v 7) + (Tval u v f ⟨8, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 7)) * circulation G (pt u v 0) (pt u v 4) (pt u v 7) + (Tval u v f ⟨8, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 3)) * circulation G (pt u v 2) (pt u v 6) (pt u v 3) + (Tval u v f ⟨8, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 8)) * circulation G (pt u v 5) (pt u v 1) (pt u v 8) + (Tval u v f ⟨9, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 7)) * circulation G (pt u v 0) (pt u v 4) (pt u v 7) + (Tval u v f ⟨9, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 8)) * circulation G (pt u v 2) (pt u v 6) (pt u v 8) + (Tval u v f ⟨9, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 3)) * circulation G (pt u v 5) (pt u v 1) (pt u v 3) + (Tval u v f ⟨10, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 7)) * circulation G (pt u v 0) (pt u v 6) (pt u v 7) + (Tval u v f ⟨10, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 3)) * circulation G (pt u v 2) (pt u v 1) (pt u v 3) + (Tval u v f ⟨10, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 8)) * circulation G (pt u v 5) (pt u v 4) (pt u v 8) + (Tval u v f ⟨11, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 7)) * circulation G (pt u v 0) (pt u v 6) (pt u v 7) + (Tval u v f ⟨11, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 8)) * circulation G (pt u v 2) (pt u v 1) (pt u v 8) + (Tval u v f ⟨11, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 3)) * circulation G (pt u v 5) (pt u v 4) (pt u v 3) + (Tval u v f ⟨12, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 8)) * circulation G (pt u v 0) (pt u v 6) (pt u v 8) + (Tval u v f ⟨12, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 3)) * circulation G (pt u v 2) (pt u v 1) (pt u v 3) + (Tval u v f ⟨12, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 7)) * circulation G (pt u v 5) (pt u v 4) (pt u v 7) + (Tval u v f ⟨13, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 8)) * circulation G (pt u v 0) (pt u v 6) (pt u v 8) + (Tval u v f ⟨13, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 7)) * circulation G (pt u v 2) (pt u v 1) (pt u v 7) + (Tval u v f ⟨13, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 3)) * circulation G (pt u v 5) (pt u v 4) (pt u v 3) + (Tval u v f ⟨14, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 7)) * circulation G (pt u v 0) (pt u v 6) (pt u v 7) + (Tval u v f ⟨14, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 3)) * circulation G (pt u v 2) (pt u v 4) (pt u v 3) + (Tval u v f ⟨14, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 8)) * circulation G (pt u v 5) (pt u v 1) (pt u v 8) + (Tval u v f ⟨15, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 7)) * circulation G (pt u v 0) (pt u v 6) (pt u v 7) + (Tval u v f ⟨15, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 8)) * circulation G (pt u v 2) (pt u v 4) (pt u v 8) + (Tval u v f ⟨15, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 3)) * circulation G (pt u v 5) (pt u v 1) (pt u v 3) + (Tval u v f ⟨16, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 8)) * circulation G (pt u v 0) (pt u v 6) (pt u v 8) + (Tval u v f ⟨16, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 3)) * circulation G (pt u v 2) (pt u v 4) (pt u v 3) + (Tval u v f ⟨16, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 7)) * circulation G (pt u v 5) (pt u v 1) (pt u v 7) + (Tval u v f ⟨17, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 8)) * circulation G (pt u v 0) (pt u v 6) (pt u v 8) + (Tval u v f ⟨17, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 7)) * circulation G (pt u v 2) (pt u v 4) (pt u v 7) + (Tval u v f ⟨17, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 3)) * circulation G (pt u v 5) (pt u v 1) (pt u v 3) = (((Tval u v f ⟨0, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 3)) * circulation G (pt u v 0) (pt u v 1) (pt u v 3) + (Tval u v f ⟨3, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 3)) * circulation G (pt u v 0) (pt u v 1) (pt u v 3))) + (((Tval u v f ⟨1, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 8)) * circulation G (pt u v 0) (pt u v 1) (pt u v 8) + (Tval u v f ⟨2, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 8)) * circulation G (pt u v 0) (pt u v 1) (pt u v 8) + (Tval u v f ⟨4, by omega⟩ / det (pt u v 0) (pt u v 1) (pt u v 8)) * circulation G (pt u v 0) (pt u v 1) (pt u v 8))) + (((Tval u v f ⟨6, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 3)) * circulation G (pt u v 0) (pt u v 4) (pt u v 3) + (Tval u v f ⟨7, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 3)) * circulation G (pt u v 0) (pt u v 4) (pt u v 3))) + (((Tval u v f ⟨5, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 7)) * circulation G (pt u v 0) (pt u v 4) (pt u v 7) + (Tval u v f ⟨8, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 7)) * circulation G (pt u v 0) (pt u v 4) (pt u v 7) + (Tval u v f ⟨9, by omega⟩ / det (pt u v 0) (pt u v 4) (pt u v 7)) * circulation G (pt u v 0) (pt u v 4) (pt u v 7))) + (((Tval u v f ⟨10, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 7)) * circulation G (pt u v 0) (pt u v 6) (pt u v 7) + (Tval u v f ⟨11, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 7)) * circulation G (pt u v 0) (pt u v 6) (pt u v 7) + (Tval u v f ⟨14, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 7)) * circulation G (pt u v 0) (pt u v 6) (pt u v 7) + (Tval u v f ⟨15, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 7)) * circulation G (pt u v 0) (pt u v 6) (pt u v 7))) + (((Tval u v f ⟨12, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 8)) * circulation G (pt u v 0) (pt u v 6) (pt u v 8) + (Tval u v f ⟨13, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 8)) * circulation G (pt u v 0) (pt u v 6) (pt u v 8) + (Tval u v f ⟨16, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 8)) * circulation G (pt u v 0) (pt u v 6) (pt u v 8) + (Tval u v f ⟨17, by omega⟩ / det (pt u v 0) (pt u v 6) (pt u v 8)) * circulation G (pt u v 0) (pt u v 6) (pt u v 8))) + (((Tval u v f ⟨5, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 3)) * circulation G (pt u v 2) (pt u v 1) (pt u v 3) + (Tval u v f ⟨10, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 3)) * circulation G (pt u v 2) (pt u v 1) (pt u v 3) + (Tval u v f ⟨12, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 3)) * circulation G (pt u v 2) (pt u v 1) (pt u v 3))) + (((Tval u v f ⟨13, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 7)) * circulation G (pt u v 2) (pt u v 1) (pt u v 7))) + (((Tval u v f ⟨11, by omega⟩ / det (pt u v 2) (pt u v 1) (pt u v 8)) * circulation G (pt u v 2) (pt u v 1) (pt u v 8))) + (((Tval u v f ⟨1, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 3)) * circulation G (pt u v 2) (pt u v 4) (pt u v 3) + (Tval u v f ⟨14, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 3)) * circulation G (pt u v 2) (pt u v 4) (pt u v 3) + (Tval u v f ⟨16, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 3)) * circulation G (pt u v 2) (pt u v 4) (pt u v 3))) + (((Tval u v f ⟨2, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 7)) * circulation G (pt u v 2) (pt u v 4) (pt u v 7) + (Tval u v f ⟨17, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 7)) * circulation G (pt u v 2) (pt u v 4) (pt u v 7))) + (((Tval u v f ⟨0, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 8)) * circulation G (pt u v 2) (pt u v 4) (pt u v 8) + (Tval u v f ⟨15, by omega⟩ / det (pt u v 2) (pt u v 4) (pt u v 8)) * circulation G (pt u v 2) (pt u v 4) (pt u v 8))) + (((Tval u v f ⟨8, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 3)) * circulation G (pt u v 2) (pt u v 6) (pt u v 3))) + (((Tval u v f ⟨3, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 7)) * circulation G (pt u v 2) (pt u v 6) (pt u v 7) + (Tval u v f ⟨4, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 7)) * circulation G (pt u v 2) (pt u v 6) (pt u v 7) + (Tval u v f ⟨6, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 7)) * circulation G (pt u v 2) (pt u v 6) (pt u v 7))) + (((Tval u v f ⟨7, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 8)) * circulation G (pt u v 2) (pt u v 6) (pt u v 8) + (Tval u v f ⟨9, by omega⟩ / det (pt u v 2) (pt u v 6) (pt u v 8)) * circulation G (pt u v 2) (pt u v 6) (pt u v 8))) + (((Tval u v f ⟨9, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 3)) * circulation G (pt u v 5) (pt u v 1) (pt u v 3) + (Tval u v f ⟨15, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 3)) * circulation G (pt u v 5) (pt u v 1) (pt u v 3) + (Tval u v f ⟨17, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 3)) * circulation G (pt u v 5) (pt u v 1) (pt u v 3))) + (((Tval u v f ⟨7, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 7)) * circulation G (pt u v 5) (pt u v 1) (pt u v 7) + (Tval u v f ⟨16, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 7)) * circulation G (pt u v 5) (pt u v 1) (pt u v 7))) + (((Tval u v f ⟨6, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 8)) * circulation G (pt u v 5) (pt u v 1) (pt u v 8) + (Tval u v f ⟨8, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 8)) * circulation G (pt u v 5) (pt u v 1) (pt u v 8) + (Tval u v f ⟨14, by omega⟩ / det (pt u v 5) (pt u v 1) (pt u v 8)) * circulation G (pt u v 5) (pt u v 1) (pt u v 8))) + (((Tval u v f ⟨4, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 3)) * circulation G (pt u v 5) (pt u v 4) (pt u v 3) + (Tval u v f ⟨11, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 3)) * circulation G (pt u v 5) (pt u v 4) (pt u v 3) + (Tval u v f ⟨13, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 3)) * circulation G (pt u v 5) (pt u v 4) (pt u v 3))) + (((Tval u v f ⟨12, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 7)) * circulation G (pt u v 5) (pt u v 4) (pt u v 7))) + (((Tval u v f ⟨3, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 8)) * circulation G (pt u v 5) (pt u v 4) (pt u v 8) + (Tval u v f ⟨10, by omega⟩ / det (pt u v 5) (pt u v 4) (pt u v 8)) * circulation G (pt u v 5) (pt u v 4) (pt u v 8))) + (((Tval u v f ⟨2, by omega⟩ / det (pt u v 5) (pt u v 6) (pt u v 3)) * circulation G (pt u v 5) (pt u v 6) (pt u v 3))) + (((Tval u v f ⟨0, by omega⟩ / det (pt u v 5) (pt u v 6) (pt u v 7)) * circulation G (pt u v 5) (pt u v 6) (pt u v 7) + (Tval u v f ⟨1, by omega⟩ / det (pt u v 5) (pt u v 6) (pt u v 7)) * circulation G (pt u v 5) (pt u v 6) (pt u v 7))) + (((Tval u v f ⟨5, by omega⟩ / det (pt u v 5) (pt u v 6) (pt u v 8)) * circulation G (pt u v 5) (pt u v 6) (pt u v 8))) := by abel
    rw [hrearr, hg_0, hg_1, hg_2, hg_3, hg_4, hg_5, hg_6, hg_7, hg_8, hg_9, hg_10, hg_11, hg_12, hg_13, hg_14, hg_15, hg_16, hg_17, hg_18, hg_19, hg_20, hg_21, hg_22, hg_23]
  rw [hgroup, hbd]
  simp only [circulation]
  simp only [show ∀ a b, G (pt u v a) (pt u v b) = liftF F (pt u v 0) (pt u v a) (pt u v b) from fun _ _ => rfl,
    liftF_rev hF (pt u v 0) (pt u v 1) (pt u v 2), liftF_rev hF (pt u v 0) (pt u v 2) (pt u v 3), liftF_rev hF (pt u v 0) (pt u v 3) (pt u v 4), liftF_rev hF (pt u v 0) (pt u v 1) (pt u v 5), liftF_rev hF (pt u v 0) (pt u v 4) (pt u v 5), liftF_rev hF (pt u v 0) (pt u v 3) (pt u v 6), liftF_rev hF (pt u v 0) (pt u v 2) (pt u v 7), liftF_rev hF (pt u v 0) (pt u v 5) (pt u v 7), liftF_rev hF (pt u v 0) (pt u v 2) (pt u v 8), liftF_rev hF (pt u v 0) (pt u v 5) (pt u v 8),
    liftF_zero_l hF, liftF_zero_r hF]
  have h17 : liftF F (pt u v 0) (pt u v 1) (pt u v 7) = 0 := liftF_17 hF u v
  have h71 : liftF F (pt u v 0) (pt u v 7) (pt u v 1) = 0 := by rw [liftF_rev hF, h17, neg_zero]
  have h48 : liftF F (pt u v 0) (pt u v 4) (pt u v 8) = 0 := liftF_48 hF u v
  have h84 : liftF F (pt u v 0) (pt u v 8) (pt u v 4) = 0 := by rw [liftF_rev hF, h48, neg_zero]
  simp only [h17, h71, h48, h84, zero_add, add_zero, neg_zero]
  have heb_0 : (1 : ℝ) * ctri ⟨6, by omega⟩ + (1 : ℝ) * ctri ⟨7, by omega⟩ + (1 : ℝ) * ctri ⟨8, by omega⟩ = den := by
    have hk0 := verified _ _ ebal_0_0 u v
    have hk1 := verified _ _ ebal_0_1 u v
    have hk2 := verified _ _ ebal_0_2 u v
    have hk3 := verified _ _ ebal_0_3 u v
    simp only [plus_apply, minus_apply, show val u v [] = 0 from rfl] at hk0 hk1 hk2 hk3
    have h0 : ((1 : ℝ) * val u v C_6_0 + (1 : ℝ) * val u v C_7_0 + (1 : ℝ) * val u v C_8_0) = 0 := by linarith only [hk0]
    have h1 : ((1 : ℝ) * val u v C_6_1 + (1 : ℝ) * val u v C_7_1 + (1 : ℝ) * val u v C_8_1) = 0 := by linarith only [hk1]
    have h2 : ((1 : ℝ) * val u v C_6_2 + (1 : ℝ) * val u v C_7_2 + (1 : ℝ) * val u v C_8_2) = 0 := by linarith only [hk2]
    have hlast : ((1 : ℝ) * val u v C_6_3 + (1 : ℝ) * val u v C_7_3 + (1 : ℝ) * val u v C_8_3) = val u v d_uv := by linarith only [hk3]
    have hrw : ((1 : ℝ) * ctri ⟨6, by omega⟩ + (1 : ℝ) * ctri ⟨7, by omega⟩ + (1 : ℝ) * ctri ⟨8, by omega⟩) = ((1 : ℝ) * val u v C_6_0 + (1 : ℝ) * val u v C_7_0 + (1 : ℝ) * val u v C_8_0) * f 0 + ((1 : ℝ) * val u v C_6_1 + (1 : ℝ) * val u v C_7_1 + (1 : ℝ) * val u v C_8_1) * f 1 + ((1 : ℝ) * val u v C_6_2 + (1 : ℝ) * val u v C_7_2 + (1 : ℝ) * val u v C_8_2) * f 2 + ((1 : ℝ) * val u v C_6_3 + (1 : ℝ) * val u v C_7_3 + (1 : ℝ) * val u v C_8_3) * f 3 := by rw [hC_6, hC_7, hC_8]; simp only [mul_add, add_mul, one_mul, neg_one_mul, neg_mul]; try abel
    rw [hrw, h0, h1, h2, hlast]; simp only [zero_mul, zero_add]; rfl
  have heb_1 : (1 : ℝ) * ctri ⟨0, by omega⟩ + (-1 : ℝ) * ctri ⟨6, by omega⟩ + (1 : ℝ) * ctri ⟨15, by omega⟩ = 0 := by
    have hk0 := verified _ _ ebal_1_0 u v
    have hk1 := verified _ _ ebal_1_1 u v
    have hk2 := verified _ _ ebal_1_2 u v
    have hk3 := verified _ _ ebal_1_3 u v
    simp only [plus_apply, minus_apply, show val u v [] = 0 from rfl] at hk0 hk1 hk2 hk3
    have h0 : ((1 : ℝ) * val u v C_0_0 + (-1 : ℝ) * val u v C_6_0 + (1 : ℝ) * val u v C_15_0) = 0 := by linarith only [hk0]
    have h1 : ((1 : ℝ) * val u v C_0_1 + (-1 : ℝ) * val u v C_6_1 + (1 : ℝ) * val u v C_15_1) = 0 := by linarith only [hk1]
    have h2 : ((1 : ℝ) * val u v C_0_2 + (-1 : ℝ) * val u v C_6_2 + (1 : ℝ) * val u v C_15_2) = 0 := by linarith only [hk2]
    have h3 : ((1 : ℝ) * val u v C_0_3 + (-1 : ℝ) * val u v C_6_3 + (1 : ℝ) * val u v C_15_3) = 0 := by linarith only [hk3]
    have hrw : ((1 : ℝ) * ctri ⟨0, by omega⟩ + (-1 : ℝ) * ctri ⟨6, by omega⟩ + (1 : ℝ) * ctri ⟨15, by omega⟩) = ((1 : ℝ) * val u v C_0_0 + (-1 : ℝ) * val u v C_6_0 + (1 : ℝ) * val u v C_15_0) * f 0 + ((1 : ℝ) * val u v C_0_1 + (-1 : ℝ) * val u v C_6_1 + (1 : ℝ) * val u v C_15_1) * f 1 + ((1 : ℝ) * val u v C_0_2 + (-1 : ℝ) * val u v C_6_2 + (1 : ℝ) * val u v C_15_2) * f 2 + ((1 : ℝ) * val u v C_0_3 + (-1 : ℝ) * val u v C_6_3 + (1 : ℝ) * val u v C_15_3) * f 3 := by rw [hC_0, hC_6, hC_15]; simp only [mul_add, add_mul, one_mul, neg_one_mul, neg_mul]; try abel
    rw [hrw, h0, h1, h2, h3]; simp only [zero_mul, add_zero]
  have heb_2 : (-1 : ℝ) * ctri ⟨15, by omega⟩ + (1 : ℝ) * ctri ⟨16, by omega⟩ + (1 : ℝ) * ctri ⟨17, by omega⟩ = 0 := by
    have hk0 := verified _ _ ebal_2_0 u v
    have hk1 := verified _ _ ebal_2_1 u v
    have hk2 := verified _ _ ebal_2_2 u v
    have hk3 := verified _ _ ebal_2_3 u v
    simp only [plus_apply, minus_apply, show val u v [] = 0 from rfl] at hk0 hk1 hk2 hk3
    have h0 : ((-1 : ℝ) * val u v C_15_0 + (1 : ℝ) * val u v C_16_0 + (1 : ℝ) * val u v C_17_0) = 0 := by linarith only [hk0]
    have h1 : ((-1 : ℝ) * val u v C_15_1 + (1 : ℝ) * val u v C_16_1 + (1 : ℝ) * val u v C_17_1) = 0 := by linarith only [hk1]
    have h2 : ((-1 : ℝ) * val u v C_15_2 + (1 : ℝ) * val u v C_16_2 + (1 : ℝ) * val u v C_17_2) = 0 := by linarith only [hk2]
    have h3 : ((-1 : ℝ) * val u v C_15_3 + (1 : ℝ) * val u v C_16_3 + (1 : ℝ) * val u v C_17_3) = 0 := by linarith only [hk3]
    have hrw : ((-1 : ℝ) * ctri ⟨15, by omega⟩ + (1 : ℝ) * ctri ⟨16, by omega⟩ + (1 : ℝ) * ctri ⟨17, by omega⟩) = ((-1 : ℝ) * val u v C_15_0 + (1 : ℝ) * val u v C_16_0 + (1 : ℝ) * val u v C_17_0) * f 0 + ((-1 : ℝ) * val u v C_15_1 + (1 : ℝ) * val u v C_16_1 + (1 : ℝ) * val u v C_17_1) * f 1 + ((-1 : ℝ) * val u v C_15_2 + (1 : ℝ) * val u v C_16_2 + (1 : ℝ) * val u v C_17_2) * f 2 + ((-1 : ℝ) * val u v C_15_3 + (1 : ℝ) * val u v C_16_3 + (1 : ℝ) * val u v C_17_3) * f 3 := by rw [hC_15, hC_16, hC_17]; simp only [mul_add, add_mul, one_mul, neg_one_mul, neg_mul]; try abel
    rw [hrw, h0, h1, h2, h3]; simp only [zero_mul, add_zero]
  have heb_3 : (1 : ℝ) * ctri ⟨1, by omega⟩ + (-1 : ℝ) * ctri ⟨8, by omega⟩ + (-1 : ℝ) * ctri ⟨17, by omega⟩ = 0 := by
    have hk0 := verified _ _ ebal_3_0 u v
    have hk1 := verified _ _ ebal_3_1 u v
    have hk2 := verified _ _ ebal_3_2 u v
    have hk3 := verified _ _ ebal_3_3 u v
    simp only [plus_apply, minus_apply, show val u v [] = 0 from rfl] at hk0 hk1 hk2 hk3
    have h0 : ((1 : ℝ) * val u v C_1_0 + (-1 : ℝ) * val u v C_8_0 + (-1 : ℝ) * val u v C_17_0) = 0 := by linarith only [hk0]
    have h1 : ((1 : ℝ) * val u v C_1_1 + (-1 : ℝ) * val u v C_8_1 + (-1 : ℝ) * val u v C_17_1) = 0 := by linarith only [hk1]
    have h2 : ((1 : ℝ) * val u v C_1_2 + (-1 : ℝ) * val u v C_8_2 + (-1 : ℝ) * val u v C_17_2) = 0 := by linarith only [hk2]
    have h3 : ((1 : ℝ) * val u v C_1_3 + (-1 : ℝ) * val u v C_8_3 + (-1 : ℝ) * val u v C_17_3) = 0 := by linarith only [hk3]
    have hrw : ((1 : ℝ) * ctri ⟨1, by omega⟩ + (-1 : ℝ) * ctri ⟨8, by omega⟩ + (-1 : ℝ) * ctri ⟨17, by omega⟩) = ((1 : ℝ) * val u v C_1_0 + (-1 : ℝ) * val u v C_8_0 + (-1 : ℝ) * val u v C_17_0) * f 0 + ((1 : ℝ) * val u v C_1_1 + (-1 : ℝ) * val u v C_8_1 + (-1 : ℝ) * val u v C_17_1) * f 1 + ((1 : ℝ) * val u v C_1_2 + (-1 : ℝ) * val u v C_8_2 + (-1 : ℝ) * val u v C_17_2) * f 2 + ((1 : ℝ) * val u v C_1_3 + (-1 : ℝ) * val u v C_8_3 + (-1 : ℝ) * val u v C_17_3) * f 3 := by rw [hC_1, hC_8, hC_17]; simp only [mul_add, add_mul, one_mul, neg_one_mul, neg_mul]; try abel
    rw [hrw, h0, h1, h2, h3]; simp only [zero_mul, add_zero]
  have heb_4 : (1 : ℝ) * ctri ⟨6, by omega⟩ + (1 : ℝ) * ctri ⟨9, by omega⟩ + (1 : ℝ) * ctri ⟨12, by omega⟩ = den := by
    have hk0 := verified _ _ ebal_4_0 u v
    have hk1 := verified _ _ ebal_4_1 u v
    have hk2 := verified _ _ ebal_4_2 u v
    have hk3 := verified _ _ ebal_4_3 u v
    simp only [plus_apply, minus_apply, show val u v [] = 0 from rfl] at hk0 hk1 hk2 hk3
    have h0 : ((1 : ℝ) * val u v C_6_0 + (1 : ℝ) * val u v C_9_0 + (1 : ℝ) * val u v C_12_0) = 0 := by linarith only [hk0]
    have h1 : ((1 : ℝ) * val u v C_6_1 + (1 : ℝ) * val u v C_9_1 + (1 : ℝ) * val u v C_12_1) = 0 := by linarith only [hk1]
    have h2 : ((1 : ℝ) * val u v C_6_2 + (1 : ℝ) * val u v C_9_2 + (1 : ℝ) * val u v C_12_2) = 0 := by linarith only [hk2]
    have hlast : ((1 : ℝ) * val u v C_6_3 + (1 : ℝ) * val u v C_9_3 + (1 : ℝ) * val u v C_12_3) = val u v d_uv := by linarith only [hk3]
    have hrw : ((1 : ℝ) * ctri ⟨6, by omega⟩ + (1 : ℝ) * ctri ⟨9, by omega⟩ + (1 : ℝ) * ctri ⟨12, by omega⟩) = ((1 : ℝ) * val u v C_6_0 + (1 : ℝ) * val u v C_9_0 + (1 : ℝ) * val u v C_12_0) * f 0 + ((1 : ℝ) * val u v C_6_1 + (1 : ℝ) * val u v C_9_1 + (1 : ℝ) * val u v C_12_1) * f 1 + ((1 : ℝ) * val u v C_6_2 + (1 : ℝ) * val u v C_9_2 + (1 : ℝ) * val u v C_12_2) * f 2 + ((1 : ℝ) * val u v C_6_3 + (1 : ℝ) * val u v C_9_3 + (1 : ℝ) * val u v C_12_3) * f 3 := by rw [hC_6, hC_9, hC_12]; simp only [mul_add, add_mul, one_mul, neg_one_mul, neg_mul]; try abel
    rw [hrw, h0, h1, h2, hlast]; simp only [zero_mul, zero_add]; rfl
  have heb_5 : (-1 : ℝ) * ctri ⟨9, by omega⟩ + (1 : ℝ) * ctri ⟨10, by omega⟩ + (1 : ℝ) * ctri ⟨11, by omega⟩ = 0 := by
    have hk0 := verified _ _ ebal_5_0 u v
    have hk1 := verified _ _ ebal_5_1 u v
    have hk2 := verified _ _ ebal_5_2 u v
    have hk3 := verified _ _ ebal_5_3 u v
    simp only [plus_apply, minus_apply, show val u v [] = 0 from rfl] at hk0 hk1 hk2 hk3
    have h0 : ((-1 : ℝ) * val u v C_9_0 + (1 : ℝ) * val u v C_10_0 + (1 : ℝ) * val u v C_11_0) = 0 := by linarith only [hk0]
    have h1 : ((-1 : ℝ) * val u v C_9_1 + (1 : ℝ) * val u v C_10_1 + (1 : ℝ) * val u v C_11_1) = 0 := by linarith only [hk1]
    have h2 : ((-1 : ℝ) * val u v C_9_2 + (1 : ℝ) * val u v C_10_2 + (1 : ℝ) * val u v C_11_2) = 0 := by linarith only [hk2]
    have h3 : ((-1 : ℝ) * val u v C_9_3 + (1 : ℝ) * val u v C_10_3 + (1 : ℝ) * val u v C_11_3) = 0 := by linarith only [hk3]
    have hrw : ((-1 : ℝ) * ctri ⟨9, by omega⟩ + (1 : ℝ) * ctri ⟨10, by omega⟩ + (1 : ℝ) * ctri ⟨11, by omega⟩) = ((-1 : ℝ) * val u v C_9_0 + (1 : ℝ) * val u v C_10_0 + (1 : ℝ) * val u v C_11_0) * f 0 + ((-1 : ℝ) * val u v C_9_1 + (1 : ℝ) * val u v C_10_1 + (1 : ℝ) * val u v C_11_1) * f 1 + ((-1 : ℝ) * val u v C_9_2 + (1 : ℝ) * val u v C_10_2 + (1 : ℝ) * val u v C_11_2) * f 2 + ((-1 : ℝ) * val u v C_9_3 + (1 : ℝ) * val u v C_10_3 + (1 : ℝ) * val u v C_11_3) * f 3 := by rw [hC_9, hC_10, hC_11]; simp only [mul_add, add_mul, one_mul, neg_one_mul, neg_mul]; try abel
    rw [hrw, h0, h1, h2, h3]; simp only [zero_mul, add_zero]
  have heb_6 : (-1 : ℝ) * ctri ⟨12, by omega⟩ + (1 : ℝ) * ctri ⟨13, by omega⟩ + (-1 : ℝ) * ctri ⟨14, by omega⟩ = 0 := by
    have hk0 := verified _ _ ebal_6_0 u v
    have hk1 := verified _ _ ebal_6_1 u v
    have hk2 := verified _ _ ebal_6_2 u v
    have hk3 := verified _ _ ebal_6_3 u v
    simp only [plus_apply, minus_apply, show val u v [] = 0 from rfl] at hk0 hk1 hk2 hk3
    have h0 : ((-1 : ℝ) * val u v C_12_0 + (1 : ℝ) * val u v C_13_0 + (-1 : ℝ) * val u v C_14_0) = 0 := by linarith only [hk0]
    have h1 : ((-1 : ℝ) * val u v C_12_1 + (1 : ℝ) * val u v C_13_1 + (-1 : ℝ) * val u v C_14_1) = 0 := by linarith only [hk1]
    have h2 : ((-1 : ℝ) * val u v C_12_2 + (1 : ℝ) * val u v C_13_2 + (-1 : ℝ) * val u v C_14_2) = 0 := by linarith only [hk2]
    have h3 : ((-1 : ℝ) * val u v C_12_3 + (1 : ℝ) * val u v C_13_3 + (-1 : ℝ) * val u v C_14_3) = 0 := by linarith only [hk3]
    have hrw : ((-1 : ℝ) * ctri ⟨12, by omega⟩ + (1 : ℝ) * ctri ⟨13, by omega⟩ + (-1 : ℝ) * ctri ⟨14, by omega⟩) = ((-1 : ℝ) * val u v C_12_0 + (1 : ℝ) * val u v C_13_0 + (-1 : ℝ) * val u v C_14_0) * f 0 + ((-1 : ℝ) * val u v C_12_1 + (1 : ℝ) * val u v C_13_1 + (-1 : ℝ) * val u v C_14_1) * f 1 + ((-1 : ℝ) * val u v C_12_2 + (1 : ℝ) * val u v C_13_2 + (-1 : ℝ) * val u v C_14_2) * f 2 + ((-1 : ℝ) * val u v C_12_3 + (1 : ℝ) * val u v C_13_3 + (-1 : ℝ) * val u v C_14_3) * f 3 := by rw [hC_12, hC_13, hC_14]; simp only [mul_add, add_mul, one_mul, neg_one_mul, neg_mul]; try abel
    rw [hrw, h0, h1, h2, h3]; simp only [zero_mul, add_zero]
  have heb_7 : (1 : ℝ) * ctri ⟨7, by omega⟩ + (-1 : ℝ) * ctri ⟨10, by omega⟩ + (-1 : ℝ) * ctri ⟨13, by omega⟩ = 0 := by
    have hk0 := verified _ _ ebal_7_0 u v
    have hk1 := verified _ _ ebal_7_1 u v
    have hk2 := verified _ _ ebal_7_2 u v
    have hk3 := verified _ _ ebal_7_3 u v
    simp only [plus_apply, minus_apply, show val u v [] = 0 from rfl] at hk0 hk1 hk2 hk3
    have h0 : ((1 : ℝ) * val u v C_7_0 + (-1 : ℝ) * val u v C_10_0 + (-1 : ℝ) * val u v C_13_0) = 0 := by linarith only [hk0]
    have h1 : ((1 : ℝ) * val u v C_7_1 + (-1 : ℝ) * val u v C_10_1 + (-1 : ℝ) * val u v C_13_1) = 0 := by linarith only [hk1]
    have h2 : ((1 : ℝ) * val u v C_7_2 + (-1 : ℝ) * val u v C_10_2 + (-1 : ℝ) * val u v C_13_2) = 0 := by linarith only [hk2]
    have h3 : ((1 : ℝ) * val u v C_7_3 + (-1 : ℝ) * val u v C_10_3 + (-1 : ℝ) * val u v C_13_3) = 0 := by linarith only [hk3]
    have hrw : ((1 : ℝ) * ctri ⟨7, by omega⟩ + (-1 : ℝ) * ctri ⟨10, by omega⟩ + (-1 : ℝ) * ctri ⟨13, by omega⟩) = ((1 : ℝ) * val u v C_7_0 + (-1 : ℝ) * val u v C_10_0 + (-1 : ℝ) * val u v C_13_0) * f 0 + ((1 : ℝ) * val u v C_7_1 + (-1 : ℝ) * val u v C_10_1 + (-1 : ℝ) * val u v C_13_1) * f 1 + ((1 : ℝ) * val u v C_7_2 + (-1 : ℝ) * val u v C_10_2 + (-1 : ℝ) * val u v C_13_2) * f 2 + ((1 : ℝ) * val u v C_7_3 + (-1 : ℝ) * val u v C_10_3 + (-1 : ℝ) * val u v C_13_3) * f 3 := by rw [hC_7, hC_10, hC_13]; simp only [mul_add, add_mul, one_mul, neg_one_mul, neg_mul]; try abel
    rw [hrw, h0, h1, h2, h3]; simp only [zero_mul, add_zero]
  have heb_8 : (1 : ℝ) * ctri ⟨8, by omega⟩ + (-1 : ℝ) * ctri ⟨11, by omega⟩ + (1 : ℝ) * ctri ⟨14, by omega⟩ = 0 := by
    have hk0 := verified _ _ ebal_8_0 u v
    have hk1 := verified _ _ ebal_8_1 u v
    have hk2 := verified _ _ ebal_8_2 u v
    have hk3 := verified _ _ ebal_8_3 u v
    simp only [plus_apply, minus_apply, show val u v [] = 0 from rfl] at hk0 hk1 hk2 hk3
    have h0 : ((1 : ℝ) * val u v C_8_0 + (-1 : ℝ) * val u v C_11_0 + (1 : ℝ) * val u v C_14_0) = 0 := by linarith only [hk0]
    have h1 : ((1 : ℝ) * val u v C_8_1 + (-1 : ℝ) * val u v C_11_1 + (1 : ℝ) * val u v C_14_1) = 0 := by linarith only [hk1]
    have h2 : ((1 : ℝ) * val u v C_8_2 + (-1 : ℝ) * val u v C_11_2 + (1 : ℝ) * val u v C_14_2) = 0 := by linarith only [hk2]
    have h3 : ((1 : ℝ) * val u v C_8_3 + (-1 : ℝ) * val u v C_11_3 + (1 : ℝ) * val u v C_14_3) = 0 := by linarith only [hk3]
    have hrw : ((1 : ℝ) * ctri ⟨8, by omega⟩ + (-1 : ℝ) * ctri ⟨11, by omega⟩ + (1 : ℝ) * ctri ⟨14, by omega⟩) = ((1 : ℝ) * val u v C_8_0 + (-1 : ℝ) * val u v C_11_0 + (1 : ℝ) * val u v C_14_0) * f 0 + ((1 : ℝ) * val u v C_8_1 + (-1 : ℝ) * val u v C_11_1 + (1 : ℝ) * val u v C_14_1) * f 1 + ((1 : ℝ) * val u v C_8_2 + (-1 : ℝ) * val u v C_11_2 + (1 : ℝ) * val u v C_14_2) * f 2 + ((1 : ℝ) * val u v C_8_3 + (-1 : ℝ) * val u v C_11_3 + (1 : ℝ) * val u v C_14_3) * f 3 := by rw [hC_8, hC_11, hC_14]; simp only [mul_add, add_mul, one_mul, neg_one_mul, neg_mul]; try abel
    rw [hrw, h0, h1, h2, h3]; simp only [zero_mul, add_zero]
  have heb_9 : (1 : ℝ) * ctri ⟨2, by omega⟩ + (1 : ℝ) * ctri ⟨9, by omega⟩ + (1 : ℝ) * ctri ⟨18, by omega⟩ = den := by
    have hk0 := verified _ _ ebal_9_0 u v
    have hk1 := verified _ _ ebal_9_1 u v
    have hk2 := verified _ _ ebal_9_2 u v
    have hk3 := verified _ _ ebal_9_3 u v
    simp only [plus_apply, minus_apply, show val u v [] = 0 from rfl] at hk0 hk1 hk2 hk3
    have h0 : ((1 : ℝ) * val u v C_2_0 + (1 : ℝ) * val u v C_9_0 + (1 : ℝ) * val u v C_18_0) = 0 := by linarith only [hk0]
    have h1 : ((1 : ℝ) * val u v C_2_1 + (1 : ℝ) * val u v C_9_1 + (1 : ℝ) * val u v C_18_1) = 0 := by linarith only [hk1]
    have h2 : ((1 : ℝ) * val u v C_2_2 + (1 : ℝ) * val u v C_9_2 + (1 : ℝ) * val u v C_18_2) = 0 := by linarith only [hk2]
    have hlast : ((1 : ℝ) * val u v C_2_3 + (1 : ℝ) * val u v C_9_3 + (1 : ℝ) * val u v C_18_3) = val u v d_uv := by linarith only [hk3]
    have hrw : ((1 : ℝ) * ctri ⟨2, by omega⟩ + (1 : ℝ) * ctri ⟨9, by omega⟩ + (1 : ℝ) * ctri ⟨18, by omega⟩) = ((1 : ℝ) * val u v C_2_0 + (1 : ℝ) * val u v C_9_0 + (1 : ℝ) * val u v C_18_0) * f 0 + ((1 : ℝ) * val u v C_2_1 + (1 : ℝ) * val u v C_9_1 + (1 : ℝ) * val u v C_18_1) * f 1 + ((1 : ℝ) * val u v C_2_2 + (1 : ℝ) * val u v C_9_2 + (1 : ℝ) * val u v C_18_2) * f 2 + ((1 : ℝ) * val u v C_2_3 + (1 : ℝ) * val u v C_9_3 + (1 : ℝ) * val u v C_18_3) * f 3 := by rw [hC_2, hC_9, hC_18]; simp only [mul_add, add_mul, one_mul, neg_one_mul, neg_mul]; try abel
    rw [hrw, h0, h1, h2, hlast]; simp only [zero_mul, zero_add]; rfl
  have heb_10 : (1 : ℝ) * ctri ⟨15, by omega⟩ + (-1 : ℝ) * ctri ⟨18, by omega⟩ + (1 : ℝ) * ctri ⟨21, by omega⟩ = 0 := by
    have hk0 := verified _ _ ebal_10_0 u v
    have hk1 := verified _ _ ebal_10_1 u v
    have hk2 := verified _ _ ebal_10_2 u v
    have hk3 := verified _ _ ebal_10_3 u v
    simp only [plus_apply, minus_apply, show val u v [] = 0 from rfl] at hk0 hk1 hk2 hk3
    have h0 : ((1 : ℝ) * val u v C_15_0 + (-1 : ℝ) * val u v C_18_0 + (1 : ℝ) * val u v C_21_0) = 0 := by linarith only [hk0]
    have h1 : ((1 : ℝ) * val u v C_15_1 + (-1 : ℝ) * val u v C_18_1 + (1 : ℝ) * val u v C_21_1) = 0 := by linarith only [hk1]
    have h2 : ((1 : ℝ) * val u v C_15_2 + (-1 : ℝ) * val u v C_18_2 + (1 : ℝ) * val u v C_21_2) = 0 := by linarith only [hk2]
    have h3 : ((1 : ℝ) * val u v C_15_3 + (-1 : ℝ) * val u v C_18_3 + (1 : ℝ) * val u v C_21_3) = 0 := by linarith only [hk3]
    have hrw : ((1 : ℝ) * ctri ⟨15, by omega⟩ + (-1 : ℝ) * ctri ⟨18, by omega⟩ + (1 : ℝ) * ctri ⟨21, by omega⟩) = ((1 : ℝ) * val u v C_15_0 + (-1 : ℝ) * val u v C_18_0 + (1 : ℝ) * val u v C_21_0) * f 0 + ((1 : ℝ) * val u v C_15_1 + (-1 : ℝ) * val u v C_18_1 + (1 : ℝ) * val u v C_21_1) * f 1 + ((1 : ℝ) * val u v C_15_2 + (-1 : ℝ) * val u v C_18_2 + (1 : ℝ) * val u v C_21_2) * f 2 + ((1 : ℝ) * val u v C_15_3 + (-1 : ℝ) * val u v C_18_3 + (1 : ℝ) * val u v C_21_3) * f 3 := by rw [hC_15, hC_18, hC_21]; simp only [mul_add, add_mul, one_mul, neg_one_mul, neg_mul]; try abel
    rw [hrw, h0, h1, h2, h3]; simp only [zero_mul, add_zero]
  have heb_11 : (1 : ℝ) * ctri ⟨12, by omega⟩ + (-1 : ℝ) * ctri ⟨21, by omega⟩ = 0 := by
    have hk0 := verified _ _ ebal_11_0 u v
    have hk1 := verified _ _ ebal_11_1 u v
    have hk2 := verified _ _ ebal_11_2 u v
    have hk3 := verified _ _ ebal_11_3 u v
    simp only [plus_apply, minus_apply, show val u v [] = 0 from rfl] at hk0 hk1 hk2 hk3
    have h0 : ((1 : ℝ) * val u v C_12_0 + (-1 : ℝ) * val u v C_21_0) = 0 := by linarith only [hk0]
    have h1 : ((1 : ℝ) * val u v C_12_1 + (-1 : ℝ) * val u v C_21_1) = 0 := by linarith only [hk1]
    have h2 : ((1 : ℝ) * val u v C_12_2 + (-1 : ℝ) * val u v C_21_2) = 0 := by linarith only [hk2]
    have h3 : ((1 : ℝ) * val u v C_12_3 + (-1 : ℝ) * val u v C_21_3) = 0 := by linarith only [hk3]
    have hrw : ((1 : ℝ) * ctri ⟨12, by omega⟩ + (-1 : ℝ) * ctri ⟨21, by omega⟩) = ((1 : ℝ) * val u v C_12_0 + (-1 : ℝ) * val u v C_21_0) * f 0 + ((1 : ℝ) * val u v C_12_1 + (-1 : ℝ) * val u v C_21_1) * f 1 + ((1 : ℝ) * val u v C_12_2 + (-1 : ℝ) * val u v C_21_2) * f 2 + ((1 : ℝ) * val u v C_12_3 + (-1 : ℝ) * val u v C_21_3) * f 3 := by rw [hC_12, hC_21]; simp only [mul_add, add_mul, one_mul, neg_one_mul, neg_mul]; try abel
    rw [hrw, h0, h1, h2, h3]; simp only [zero_mul, add_zero]
  have heb_12 : (1 : ℝ) * ctri ⟨18, by omega⟩ + (-1 : ℝ) * ctri ⟨19, by omega⟩ + (-1 : ℝ) * ctri ⟨20, by omega⟩ = 0 := by
    have hk0 := verified _ _ ebal_12_0 u v
    have hk1 := verified _ _ ebal_12_1 u v
    have hk2 := verified _ _ ebal_12_2 u v
    have hk3 := verified _ _ ebal_12_3 u v
    simp only [plus_apply, minus_apply, show val u v [] = 0 from rfl] at hk0 hk1 hk2 hk3
    have h0 : ((1 : ℝ) * val u v C_18_0 + (-1 : ℝ) * val u v C_19_0 + (-1 : ℝ) * val u v C_20_0) = 0 := by linarith only [hk0]
    have h1 : ((1 : ℝ) * val u v C_18_1 + (-1 : ℝ) * val u v C_19_1 + (-1 : ℝ) * val u v C_20_1) = 0 := by linarith only [hk1]
    have h2 : ((1 : ℝ) * val u v C_18_2 + (-1 : ℝ) * val u v C_19_2 + (-1 : ℝ) * val u v C_20_2) = 0 := by linarith only [hk2]
    have h3 : ((1 : ℝ) * val u v C_18_3 + (-1 : ℝ) * val u v C_19_3 + (-1 : ℝ) * val u v C_20_3) = 0 := by linarith only [hk3]
    have hrw : ((1 : ℝ) * ctri ⟨18, by omega⟩ + (-1 : ℝ) * ctri ⟨19, by omega⟩ + (-1 : ℝ) * ctri ⟨20, by omega⟩) = ((1 : ℝ) * val u v C_18_0 + (-1 : ℝ) * val u v C_19_0 + (-1 : ℝ) * val u v C_20_0) * f 0 + ((1 : ℝ) * val u v C_18_1 + (-1 : ℝ) * val u v C_19_1 + (-1 : ℝ) * val u v C_20_1) * f 1 + ((1 : ℝ) * val u v C_18_2 + (-1 : ℝ) * val u v C_19_2 + (-1 : ℝ) * val u v C_20_2) * f 2 + ((1 : ℝ) * val u v C_18_3 + (-1 : ℝ) * val u v C_19_3 + (-1 : ℝ) * val u v C_20_3) * f 3 := by rw [hC_18, hC_19, hC_20]; simp only [mul_add, add_mul, one_mul, neg_one_mul, neg_mul]; try abel
    rw [hrw, h0, h1, h2, h3]; simp only [zero_mul, add_zero]
  have heb_13 : (-1 : ℝ) * ctri ⟨3, by omega⟩ + (1 : ℝ) * ctri ⟨10, by omega⟩ + (1 : ℝ) * ctri ⟨19, by omega⟩ = 0 := by
    have hk0 := verified _ _ ebal_13_0 u v
    have hk1 := verified _ _ ebal_13_1 u v
    have hk2 := verified _ _ ebal_13_2 u v
    have hk3 := verified _ _ ebal_13_3 u v
    simp only [plus_apply, minus_apply, show val u v [] = 0 from rfl] at hk0 hk1 hk2 hk3
    have h0 : ((-1 : ℝ) * val u v C_3_0 + (1 : ℝ) * val u v C_10_0 + (1 : ℝ) * val u v C_19_0) = 0 := by linarith only [hk0]
    have h1 : ((-1 : ℝ) * val u v C_3_1 + (1 : ℝ) * val u v C_10_1 + (1 : ℝ) * val u v C_19_1) = 0 := by linarith only [hk1]
    have h2 : ((-1 : ℝ) * val u v C_3_2 + (1 : ℝ) * val u v C_10_2 + (1 : ℝ) * val u v C_19_2) = 0 := by linarith only [hk2]
    have h3 : ((-1 : ℝ) * val u v C_3_3 + (1 : ℝ) * val u v C_10_3 + (1 : ℝ) * val u v C_19_3) = 0 := by linarith only [hk3]
    have hrw : ((-1 : ℝ) * ctri ⟨3, by omega⟩ + (1 : ℝ) * ctri ⟨10, by omega⟩ + (1 : ℝ) * ctri ⟨19, by omega⟩) = ((-1 : ℝ) * val u v C_3_0 + (1 : ℝ) * val u v C_10_0 + (1 : ℝ) * val u v C_19_0) * f 0 + ((-1 : ℝ) * val u v C_3_1 + (1 : ℝ) * val u v C_10_1 + (1 : ℝ) * val u v C_19_1) * f 1 + ((-1 : ℝ) * val u v C_3_2 + (1 : ℝ) * val u v C_10_2 + (1 : ℝ) * val u v C_19_2) * f 2 + ((-1 : ℝ) * val u v C_3_3 + (1 : ℝ) * val u v C_10_3 + (1 : ℝ) * val u v C_19_3) * f 3 := by rw [hC_3, hC_10, hC_19]; simp only [mul_add, add_mul, one_mul, neg_one_mul, neg_mul]; try abel
    rw [hrw, h0, h1, h2, h3]; simp only [zero_mul, add_zero]
  have heb_14 : (1 : ℝ) * ctri ⟨21, by omega⟩ + (1 : ℝ) * ctri ⟨22, by omega⟩ + (-1 : ℝ) * ctri ⟨23, by omega⟩ = 0 := by
    have hk0 := verified _ _ ebal_14_0 u v
    have hk1 := verified _ _ ebal_14_1 u v
    have hk2 := verified _ _ ebal_14_2 u v
    have hk3 := verified _ _ ebal_14_3 u v
    simp only [plus_apply, minus_apply, show val u v [] = 0 from rfl] at hk0 hk1 hk2 hk3
    have h0 : ((1 : ℝ) * val u v C_21_0 + (1 : ℝ) * val u v C_22_0 + (-1 : ℝ) * val u v C_23_0) = 0 := by linarith only [hk0]
    have h1 : ((1 : ℝ) * val u v C_21_1 + (1 : ℝ) * val u v C_22_1 + (-1 : ℝ) * val u v C_23_1) = 0 := by linarith only [hk1]
    have h2 : ((1 : ℝ) * val u v C_21_2 + (1 : ℝ) * val u v C_22_2 + (-1 : ℝ) * val u v C_23_2) = 0 := by linarith only [hk2]
    have h3 : ((1 : ℝ) * val u v C_21_3 + (1 : ℝ) * val u v C_22_3 + (-1 : ℝ) * val u v C_23_3) = 0 := by linarith only [hk3]
    have hrw : ((1 : ℝ) * ctri ⟨21, by omega⟩ + (1 : ℝ) * ctri ⟨22, by omega⟩ + (-1 : ℝ) * ctri ⟨23, by omega⟩) = ((1 : ℝ) * val u v C_21_0 + (1 : ℝ) * val u v C_22_0 + (-1 : ℝ) * val u v C_23_0) * f 0 + ((1 : ℝ) * val u v C_21_1 + (1 : ℝ) * val u v C_22_1 + (-1 : ℝ) * val u v C_23_1) * f 1 + ((1 : ℝ) * val u v C_21_2 + (1 : ℝ) * val u v C_22_2 + (-1 : ℝ) * val u v C_23_2) * f 2 + ((1 : ℝ) * val u v C_21_3 + (1 : ℝ) * val u v C_22_3 + (-1 : ℝ) * val u v C_23_3) * f 3 := by rw [hC_21, hC_22, hC_23]; simp only [mul_add, add_mul, one_mul, neg_one_mul, neg_mul]; try abel
    rw [hrw, h0, h1, h2, h3]; simp only [zero_mul, add_zero]
  have heb_15 : (1 : ℝ) * ctri ⟨16, by omega⟩ + (-1 : ℝ) * ctri ⟨19, by omega⟩ + (-1 : ℝ) * ctri ⟨22, by omega⟩ = 0 := by
    have hk0 := verified _ _ ebal_15_0 u v
    have hk1 := verified _ _ ebal_15_1 u v
    have hk2 := verified _ _ ebal_15_2 u v
    have hk3 := verified _ _ ebal_15_3 u v
    simp only [plus_apply, minus_apply, show val u v [] = 0 from rfl] at hk0 hk1 hk2 hk3
    have h0 : ((1 : ℝ) * val u v C_16_0 + (-1 : ℝ) * val u v C_19_0 + (-1 : ℝ) * val u v C_22_0) = 0 := by linarith only [hk0]
    have h1 : ((1 : ℝ) * val u v C_16_1 + (-1 : ℝ) * val u v C_19_1 + (-1 : ℝ) * val u v C_22_1) = 0 := by linarith only [hk1]
    have h2 : ((1 : ℝ) * val u v C_16_2 + (-1 : ℝ) * val u v C_19_2 + (-1 : ℝ) * val u v C_22_2) = 0 := by linarith only [hk2]
    have h3 : ((1 : ℝ) * val u v C_16_3 + (-1 : ℝ) * val u v C_19_3 + (-1 : ℝ) * val u v C_22_3) = 0 := by linarith only [hk3]
    have hrw : ((1 : ℝ) * ctri ⟨16, by omega⟩ + (-1 : ℝ) * ctri ⟨19, by omega⟩ + (-1 : ℝ) * ctri ⟨22, by omega⟩) = ((1 : ℝ) * val u v C_16_0 + (-1 : ℝ) * val u v C_19_0 + (-1 : ℝ) * val u v C_22_0) * f 0 + ((1 : ℝ) * val u v C_16_1 + (-1 : ℝ) * val u v C_19_1 + (-1 : ℝ) * val u v C_22_1) * f 1 + ((1 : ℝ) * val u v C_16_2 + (-1 : ℝ) * val u v C_19_2 + (-1 : ℝ) * val u v C_22_2) * f 2 + ((1 : ℝ) * val u v C_16_3 + (-1 : ℝ) * val u v C_19_3 + (-1 : ℝ) * val u v C_22_3) * f 3 := by rw [hC_16, hC_19, hC_22]; simp only [mul_add, add_mul, one_mul, neg_one_mul, neg_mul]; try abel
    rw [hrw, h0, h1, h2, h3]; simp only [zero_mul, add_zero]
  have heb_16 : (1 : ℝ) * ctri ⟨17, by omega⟩ + (-1 : ℝ) * ctri ⟨20, by omega⟩ + (1 : ℝ) * ctri ⟨23, by omega⟩ = 0 := by
    have hk0 := verified _ _ ebal_16_0 u v
    have hk1 := verified _ _ ebal_16_1 u v
    have hk2 := verified _ _ ebal_16_2 u v
    have hk3 := verified _ _ ebal_16_3 u v
    simp only [plus_apply, minus_apply, show val u v [] = 0 from rfl] at hk0 hk1 hk2 hk3
    have h0 : ((1 : ℝ) * val u v C_17_0 + (-1 : ℝ) * val u v C_20_0 + (1 : ℝ) * val u v C_23_0) = 0 := by linarith only [hk0]
    have h1 : ((1 : ℝ) * val u v C_17_1 + (-1 : ℝ) * val u v C_20_1 + (1 : ℝ) * val u v C_23_1) = 0 := by linarith only [hk1]
    have h2 : ((1 : ℝ) * val u v C_17_2 + (-1 : ℝ) * val u v C_20_2 + (1 : ℝ) * val u v C_23_2) = 0 := by linarith only [hk2]
    have h3 : ((1 : ℝ) * val u v C_17_3 + (-1 : ℝ) * val u v C_20_3 + (1 : ℝ) * val u v C_23_3) = 0 := by linarith only [hk3]
    have hrw : ((1 : ℝ) * ctri ⟨17, by omega⟩ + (-1 : ℝ) * ctri ⟨20, by omega⟩ + (1 : ℝ) * ctri ⟨23, by omega⟩) = ((1 : ℝ) * val u v C_17_0 + (-1 : ℝ) * val u v C_20_0 + (1 : ℝ) * val u v C_23_0) * f 0 + ((1 : ℝ) * val u v C_17_1 + (-1 : ℝ) * val u v C_20_1 + (1 : ℝ) * val u v C_23_1) * f 1 + ((1 : ℝ) * val u v C_17_2 + (-1 : ℝ) * val u v C_20_2 + (1 : ℝ) * val u v C_23_2) * f 2 + ((1 : ℝ) * val u v C_17_3 + (-1 : ℝ) * val u v C_20_3 + (1 : ℝ) * val u v C_23_3) * f 3 := by rw [hC_17, hC_20, hC_23]; simp only [mul_add, add_mul, one_mul, neg_one_mul, neg_mul]; try abel
    rw [hrw, h0, h1, h2, h3]; simp only [zero_mul, add_zero]
  have heb_17 : (-1 : ℝ) * ctri ⟨4, by omega⟩ + (1 : ℝ) * ctri ⟨13, by omega⟩ + (1 : ℝ) * ctri ⟨22, by omega⟩ = 0 := by
    have hk0 := verified _ _ ebal_17_0 u v
    have hk1 := verified _ _ ebal_17_1 u v
    have hk2 := verified _ _ ebal_17_2 u v
    have hk3 := verified _ _ ebal_17_3 u v
    simp only [plus_apply, minus_apply, show val u v [] = 0 from rfl] at hk0 hk1 hk2 hk3
    have h0 : ((-1 : ℝ) * val u v C_4_0 + (1 : ℝ) * val u v C_13_0 + (1 : ℝ) * val u v C_22_0) = 0 := by linarith only [hk0]
    have h1 : ((-1 : ℝ) * val u v C_4_1 + (1 : ℝ) * val u v C_13_1 + (1 : ℝ) * val u v C_22_1) = 0 := by linarith only [hk1]
    have h2 : ((-1 : ℝ) * val u v C_4_2 + (1 : ℝ) * val u v C_13_2 + (1 : ℝ) * val u v C_22_2) = 0 := by linarith only [hk2]
    have h3 : ((-1 : ℝ) * val u v C_4_3 + (1 : ℝ) * val u v C_13_3 + (1 : ℝ) * val u v C_22_3) = 0 := by linarith only [hk3]
    have hrw : ((-1 : ℝ) * ctri ⟨4, by omega⟩ + (1 : ℝ) * ctri ⟨13, by omega⟩ + (1 : ℝ) * ctri ⟨22, by omega⟩) = ((-1 : ℝ) * val u v C_4_0 + (1 : ℝ) * val u v C_13_0 + (1 : ℝ) * val u v C_22_0) * f 0 + ((-1 : ℝ) * val u v C_4_1 + (1 : ℝ) * val u v C_13_1 + (1 : ℝ) * val u v C_22_1) * f 1 + ((-1 : ℝ) * val u v C_4_2 + (1 : ℝ) * val u v C_13_2 + (1 : ℝ) * val u v C_22_2) * f 2 + ((-1 : ℝ) * val u v C_4_3 + (1 : ℝ) * val u v C_13_3 + (1 : ℝ) * val u v C_22_3) * f 3 := by rw [hC_4, hC_13, hC_22]; simp only [mul_add, add_mul, one_mul, neg_one_mul, neg_mul]; try abel
    rw [hrw, h0, h1, h2, h3]; simp only [zero_mul, add_zero]
  have heb_18 : (1 : ℝ) * ctri ⟨5, by omega⟩ + (-1 : ℝ) * ctri ⟨14, by omega⟩ + (-1 : ℝ) * ctri ⟨23, by omega⟩ = 0 := by
    have hk0 := verified _ _ ebal_18_0 u v
    have hk1 := verified _ _ ebal_18_1 u v
    have hk2 := verified _ _ ebal_18_2 u v
    have hk3 := verified _ _ ebal_18_3 u v
    simp only [plus_apply, minus_apply, show val u v [] = 0 from rfl] at hk0 hk1 hk2 hk3
    have h0 : ((1 : ℝ) * val u v C_5_0 + (-1 : ℝ) * val u v C_14_0 + (-1 : ℝ) * val u v C_23_0) = 0 := by linarith only [hk0]
    have h1 : ((1 : ℝ) * val u v C_5_1 + (-1 : ℝ) * val u v C_14_1 + (-1 : ℝ) * val u v C_23_1) = 0 := by linarith only [hk1]
    have h2 : ((1 : ℝ) * val u v C_5_2 + (-1 : ℝ) * val u v C_14_2 + (-1 : ℝ) * val u v C_23_2) = 0 := by linarith only [hk2]
    have h3 : ((1 : ℝ) * val u v C_5_3 + (-1 : ℝ) * val u v C_14_3 + (-1 : ℝ) * val u v C_23_3) = 0 := by linarith only [hk3]
    have hrw : ((1 : ℝ) * ctri ⟨5, by omega⟩ + (-1 : ℝ) * ctri ⟨14, by omega⟩ + (-1 : ℝ) * ctri ⟨23, by omega⟩) = ((1 : ℝ) * val u v C_5_0 + (-1 : ℝ) * val u v C_14_0 + (-1 : ℝ) * val u v C_23_0) * f 0 + ((1 : ℝ) * val u v C_5_1 + (-1 : ℝ) * val u v C_14_1 + (-1 : ℝ) * val u v C_23_1) * f 1 + ((1 : ℝ) * val u v C_5_2 + (-1 : ℝ) * val u v C_14_2 + (-1 : ℝ) * val u v C_23_2) * f 2 + ((1 : ℝ) * val u v C_5_3 + (-1 : ℝ) * val u v C_14_3 + (-1 : ℝ) * val u v C_23_3) * f 3 := by rw [hC_5, hC_14, hC_23]; simp only [mul_add, add_mul, one_mul, neg_one_mul, neg_mul]; try abel
    rw [hrw, h0, h1, h2, h3]; simp only [zero_mul, add_zero]
  linear_combination -(liftF F (pt u v 0) (pt u v 1) (pt u v 2) * heb_0) + -(liftF F (pt u v 0) (pt u v 1) (pt u v 3) * heb_1) + -(liftF F (pt u v 0) (pt u v 1) (pt u v 5) * heb_2) + -(liftF F (pt u v 0) (pt u v 1) (pt u v 8) * heb_3) + -(liftF F (pt u v 0) (pt u v 2) (pt u v 3) * heb_4) + -(liftF F (pt u v 0) (pt u v 2) (pt u v 4) * heb_5) + -(liftF F (pt u v 0) (pt u v 2) (pt u v 6) * heb_6) + -(liftF F (pt u v 0) (pt u v 2) (pt u v 7) * heb_7) + -(liftF F (pt u v 0) (pt u v 2) (pt u v 8) * heb_8) + -(liftF F (pt u v 0) (pt u v 3) (pt u v 4) * heb_9) + -(liftF F (pt u v 0) (pt u v 3) (pt u v 5) * heb_10) + -(liftF F (pt u v 0) (pt u v 3) (pt u v 6) * heb_11) + -(liftF F (pt u v 0) (pt u v 4) (pt u v 5) * heb_12) + -(liftF F (pt u v 0) (pt u v 4) (pt u v 7) * heb_13) + -(liftF F (pt u v 0) (pt u v 5) (pt u v 6) * heb_14) + -(liftF F (pt u v 0) (pt u v 5) (pt u v 7) * heb_15) + -(liftF F (pt u v 0) (pt u v 5) (pt u v 8) * heb_16) + -(liftF F (pt u v 0) (pt u v 6) (pt u v 7) * heb_17) + -(liftF F (pt u v 0) (pt u v 6) (pt u v 8) * heb_18)
theorem published_of_weights {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (f : Fin 4 → ℝ) (hf : 0 < f 3)
    (hw : ∀ j : Fin 18, 0 ≤ ∑ k : Fin 4, val p q (Wtab j k) * f k) :
    Published (Skew.beveled 1 (U_pq p q) (V_pq p q)) 3 := by
  obtain ⟨hu, hu1, hv, hvu, hband⟩ := param_bounds hp hq
  have hv1 : V_pq p q < 1 := hvu.trans hu1
  have hS := size_uv hu hu1 hv hv1
  have hden : 0 < val (U_pq p q) (V_pq p q) d_uv * f 3 := mul_pos (d_pos hp hq) hf
  let cert : Certificate (Skew.beveled (R_uv (U_pq p q) (V_pq p q)) (H_uv (U_pq p q) (V_pq p q)) (J_uv (U_pq p q) (V_pq p q)))
      (pt (U_pq p q) (V_pq p q) 0) (pt (U_pq p q) (V_pq p q) 1) (pt (U_pq p q) (V_pq p q) 2)
      (pt (U_pq p q) (V_pq p q) 3) (pt (U_pq p q) (V_pq p q) 4) 3 (common (U_pq p q) (V_pq p q)) 18 := {
    u := uTab (U_pq p q) (V_pq p q)
    v := vTab (U_pq p q) (V_pq p q)
    w := wTab (U_pq p q) (V_pq p q)
    weight := fun j => Tval (U_pq p q) (V_pq p q) f j / (val (U_pq p q) (V_pq p q) d_uv * f 3)
    nonneg := fun j => div_nonneg (raw_wt_nonneg hp hq f j (hw j)) hden.le
    first := fun _ => slice_X hu hu1 hband hvu
    second := fun j => vTab_slice hu hu1 hband hvu j
    third := fun j => wTab_slice hu hu1 hband hvu j
    proper := fun j => proper_tab hp hq j
    covers := fun F hF => covers_id hp hq f hf F hF }
  have hmix := cert.mix hS.pent hS.order.cycle
  have hpub := (published_iff hS.pent 3).mpr hmix
  have hsh := shrink3 hS hpub
  have h1 : H_uv (U_pq p q) (V_pq p q) / R_uv (U_pq p q) (V_pq p q) = U_pq p q := by unfold H_uv; field_simp [hS.r0.ne']
  have h2 : J_uv (U_pq p q) (V_pq p q) / R_uv (U_pq p q) (V_pq p q) = V_pq p q := by unfold J_uv; field_simp [hS.r0.ne']
  rwa [h1, h2] at hsh
end PentMix.Table.Param.Skew3.J0
