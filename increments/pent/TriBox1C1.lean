import TriBox1Data
noncomputable section
namespace PentMix.Table.Param.Skew3.Box1
open PentMix.Table.Param PentMix.Table.Param.Skew3 PentMix.Table.Param.Skew3.J1 Bi
lemma adj_eq_2_0 : eq (adjOut01 23 (adjIn01 11 W_2_0)) Wb_2_0 = true := by decide +kernel
lemma adj_eq_2_1 : eq (adjOut01 23 (adjIn01 11 W_2_1)) Wb_2_1 = true := by decide +kernel
lemma adj_eq_2_2 : eq (adjOut01 23 (adjIn01 11 W_2_2)) Wb_2_2 = true := by decide +kernel
lemma wt_eq_2 : eq (times padP (plus (plus (times Wb_2_0 F_0) (times Wb_2_1 F_1)) (times Wb_2_2 F_2))) wt_2 = true := by decide +kernel
lemma wt_nn_2 : nn wt_2 = true := by decide +kernel
lemma adj_eq_3_0 : eq (adjOut01 23 (adjIn01 11 W_3_0)) Wb_3_0 = true := by decide +kernel
lemma adj_eq_3_1 : eq (adjOut01 23 (adjIn01 11 W_3_1)) Wb_3_1 = true := by decide +kernel
lemma adj_eq_3_2 : eq (adjOut01 23 (adjIn01 11 W_3_2)) Wb_3_2 = true := by decide +kernel
lemma wt_eq_3 : eq (times padP (plus (plus (times Wb_3_0 F_0) (times Wb_3_1 F_1)) (times Wb_3_2 F_2))) wt_3 = true := by decide +kernel
lemma wt_nn_3 : nn wt_3 = true := by decide +kernel
end PentMix.Table.Param.Skew3.Box1
