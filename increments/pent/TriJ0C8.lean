import TriJ0Ids
noncomputable section
namespace PentMix.Table.Param.Skew3.J0
open PentMix.Table.Param PentMix.Table.Param.Skew3 Bi
lemma W_eq_chart_8_0 : eq (fChart 8 8 L_8_0) W_8_0 = true := by decide +kernel
lemma W_eval_8_0 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    val (U_pq p q) (V_pq p q) T_8_0 * (1 + p)^8 * (1 + p + q + 2 * p * q)^8 =
      val (U_pq p q) (V_pq p q) pf_8 * val p q W_8_0 := by
  have h1 := verified _ _ T_eq_pfL_8_0 (U_pq p q) (V_pq p q)
  have h2 := verified _ _ W_eq_chart_8_0 p q
  have hall : L_8_0.all (fun r => decide (r.length ≤ 9)) = true := by decide +kernel
  have h3 := fChart_eval 8 8 L_8_0 (by decide +kernel) (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) hp hq
  rw [h1, times_apply, ← h2, h3]; ring
lemma W_eq_chart_8_1 : eq (fChart 8 8 L_8_1) W_8_1 = true := by decide +kernel
lemma W_eval_8_1 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    val (U_pq p q) (V_pq p q) T_8_1 * (1 + p)^8 * (1 + p + q + 2 * p * q)^8 =
      val (U_pq p q) (V_pq p q) pf_8 * val p q W_8_1 := by
  have h1 := verified _ _ T_eq_pfL_8_1 (U_pq p q) (V_pq p q)
  have h2 := verified _ _ W_eq_chart_8_1 p q
  have hall : L_8_1.all (fun r => decide (r.length ≤ 9)) = true := by decide +kernel
  have h3 := fChart_eval 8 8 L_8_1 (by decide +kernel) (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) hp hq
  rw [h1, times_apply, ← h2, h3]; ring
lemma W_eq_chart_8_2 : eq (fChart 8 8 L_8_2) W_8_2 = true := by decide +kernel
lemma W_eval_8_2 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    val (U_pq p q) (V_pq p q) T_8_2 * (1 + p)^8 * (1 + p + q + 2 * p * q)^8 =
      val (U_pq p q) (V_pq p q) pf_8 * val p q W_8_2 := by
  have h1 := verified _ _ T_eq_pfL_8_2 (U_pq p q) (V_pq p q)
  have h2 := verified _ _ W_eq_chart_8_2 p q
  have hall : L_8_2.all (fun r => decide (r.length ≤ 9)) = true := by decide +kernel
  have h3 := fChart_eval 8 8 L_8_2 (by decide +kernel) (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) hp hq
  rw [h1, times_apply, ← h2, h3]; ring
lemma W_eq_chart_8_3 : eq (fChart 8 8 L_8_3) W_8_3 = true := by decide +kernel
lemma W_eval_8_3 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    val (U_pq p q) (V_pq p q) T_8_3 * (1 + p)^8 * (1 + p + q + 2 * p * q)^8 =
      val (U_pq p q) (V_pq p q) pf_8 * val p q W_8_3 := by
  have h1 := verified _ _ T_eq_pfL_8_3 (U_pq p q) (V_pq p q)
  have h2 := verified _ _ W_eq_chart_8_3 p q
  have hall : L_8_3.all (fun r => decide (r.length ≤ 9)) = true := by decide +kernel
  have h3 := fChart_eval 8 8 L_8_3 (by decide +kernel) (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) hp hq
  rw [h1, times_apply, ← h2, h3]; ring
end PentMix.Table.Param.Skew3.J0
