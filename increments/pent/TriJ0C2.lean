import TriJ0Ids
noncomputable section
namespace PentMix.Table.Param.Skew3.J0
open PentMix.Table.Param PentMix.Table.Param.Skew3 Bi
lemma W_eq_chart_2_0 : eq (fChart 6 6 L_2_0) W_2_0 = true := by decide +kernel
lemma W_eval_2_0 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    val (U_pq p q) (V_pq p q) T_2_0 * (1 + p)^6 * (1 + p + q + 2 * p * q)^6 =
      val (U_pq p q) (V_pq p q) pf_2 * val p q W_2_0 := by
  have h1 := verified _ _ T_eq_pfL_2_0 (U_pq p q) (V_pq p q)
  have h2 := verified _ _ W_eq_chart_2_0 p q
  have hall : L_2_0.all (fun r => decide (r.length ≤ 7)) = true := by decide +kernel
  have h3 := fChart_eval 6 6 L_2_0 (by decide +kernel) (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) hp hq
  rw [h1, times_apply, ← h2, h3]; ring
lemma W_eq_chart_2_1 : eq (fChart 6 6 L_2_1) W_2_1 = true := by decide +kernel
lemma W_eval_2_1 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    val (U_pq p q) (V_pq p q) T_2_1 * (1 + p)^6 * (1 + p + q + 2 * p * q)^6 =
      val (U_pq p q) (V_pq p q) pf_2 * val p q W_2_1 := by
  have h1 := verified _ _ T_eq_pfL_2_1 (U_pq p q) (V_pq p q)
  have h2 := verified _ _ W_eq_chart_2_1 p q
  have hall : L_2_1.all (fun r => decide (r.length ≤ 7)) = true := by decide +kernel
  have h3 := fChart_eval 6 6 L_2_1 (by decide +kernel) (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) hp hq
  rw [h1, times_apply, ← h2, h3]; ring
lemma W_eq_chart_2_2 : eq (fChart 6 6 L_2_2) W_2_2 = true := by decide +kernel
lemma W_eval_2_2 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    val (U_pq p q) (V_pq p q) T_2_2 * (1 + p)^6 * (1 + p + q + 2 * p * q)^6 =
      val (U_pq p q) (V_pq p q) pf_2 * val p q W_2_2 := by
  have h1 := verified _ _ T_eq_pfL_2_2 (U_pq p q) (V_pq p q)
  have h2 := verified _ _ W_eq_chart_2_2 p q
  have hall : L_2_2.all (fun r => decide (r.length ≤ 7)) = true := by decide +kernel
  have h3 := fChart_eval 6 6 L_2_2 (by decide +kernel) (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) hp hq
  rw [h1, times_apply, ← h2, h3]; ring
lemma W_eq_chart_2_3 : eq (fChart 6 6 L_2_3) W_2_3 = true := by decide +kernel
lemma W_eval_2_3 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    val (U_pq p q) (V_pq p q) T_2_3 * (1 + p)^6 * (1 + p + q + 2 * p * q)^6 =
      val (U_pq p q) (V_pq p q) pf_2 * val p q W_2_3 := by
  have h1 := verified _ _ T_eq_pfL_2_3 (U_pq p q) (V_pq p q)
  have h2 := verified _ _ W_eq_chart_2_3 p q
  have hall : L_2_3.all (fun r => decide (r.length ≤ 7)) = true := by decide +kernel
  have h3 := fChart_eval 6 6 L_2_3 (by decide +kernel) (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) hp hq
  rw [h1, times_apply, ← h2, h3]; ring
end PentMix.Table.Param.Skew3.J0
