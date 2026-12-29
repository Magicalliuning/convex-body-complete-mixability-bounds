import TriJ0Ids
noncomputable section
namespace PentMix.Table.Param.Skew3.J0
open PentMix.Table.Param PentMix.Table.Param.Skew3 Bi
lemma W_eq_chart_17_0 : eq (fChart 11 11 L_17_0) W_17_0 = true := by decide +kernel
lemma W_eval_17_0 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    val (U_pq p q) (V_pq p q) T_17_0 * (1 + p)^11 * (1 + p + q + 2 * p * q)^11 =
      val (U_pq p q) (V_pq p q) pf_17 * val p q W_17_0 := by
  have h1 := verified _ _ T_eq_pfL_17_0 (U_pq p q) (V_pq p q)
  have h2 := verified _ _ W_eq_chart_17_0 p q
  have hall : L_17_0.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
  have h3 := fChart_eval 11 11 L_17_0 (by decide +kernel) (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) hp hq
  rw [h1, times_apply, ← h2, h3]; ring
lemma W_eq_chart_17_1 : eq (fChart 11 11 L_17_1) W_17_1 = true := by decide +kernel
lemma W_eval_17_1 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    val (U_pq p q) (V_pq p q) T_17_1 * (1 + p)^11 * (1 + p + q + 2 * p * q)^11 =
      val (U_pq p q) (V_pq p q) pf_17 * val p q W_17_1 := by
  have h1 := verified _ _ T_eq_pfL_17_1 (U_pq p q) (V_pq p q)
  have h2 := verified _ _ W_eq_chart_17_1 p q
  have hall : L_17_1.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
  have h3 := fChart_eval 11 11 L_17_1 (by decide +kernel) (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) hp hq
  rw [h1, times_apply, ← h2, h3]; ring
lemma W_eq_chart_17_2 : eq (fChart 11 11 L_17_2) W_17_2 = true := by decide +kernel
lemma W_eval_17_2 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    val (U_pq p q) (V_pq p q) T_17_2 * (1 + p)^11 * (1 + p + q + 2 * p * q)^11 =
      val (U_pq p q) (V_pq p q) pf_17 * val p q W_17_2 := by
  have h1 := verified _ _ T_eq_pfL_17_2 (U_pq p q) (V_pq p q)
  have h2 := verified _ _ W_eq_chart_17_2 p q
  have hall : L_17_2.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
  have h3 := fChart_eval 11 11 L_17_2 (by decide +kernel) (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) hp hq
  rw [h1, times_apply, ← h2, h3]; ring
lemma W_eq_chart_17_3 : eq (fChart 11 11 L_17_3) W_17_3 = true := by decide +kernel
lemma W_eval_17_3 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    val (U_pq p q) (V_pq p q) T_17_3 * (1 + p)^11 * (1 + p + q + 2 * p * q)^11 =
      val (U_pq p q) (V_pq p q) pf_17 * val p q W_17_3 := by
  have h1 := verified _ _ T_eq_pfL_17_3 (U_pq p q) (V_pq p q)
  have h2 := verified _ _ W_eq_chart_17_3 p q
  have hall : L_17_3.all (fun r => decide (r.length ≤ 12)) = true := by decide +kernel
  have h3 := fChart_eval 11 11 L_17_3 (by decide +kernel) (fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)) hp hq
  rw [h1, times_apply, ← h2, h3]; ring
end PentMix.Table.Param.Skew3.J0
