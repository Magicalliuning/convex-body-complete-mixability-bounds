import TriBox1Data
noncomputable section
namespace PentMix.Table.Param.Skew3.Box1
open PentMix.Table.Param PentMix.Table.Param.Skew3 PentMix.Table.Param.Skew3.J1 Bi
lemma adj_eq_0_0 : eq (adjOut01 23 (adjIn01 11 W_0_0)) Wb_0_0 = true := by decide +kernel
lemma adj_eq_0_1 : eq (adjOut01 23 (adjIn01 11 W_0_1)) Wb_0_1 = true := by decide +kernel
lemma adj_eq_0_2 : eq (adjOut01 23 (adjIn01 11 W_0_2)) Wb_0_2 = true := by decide +kernel
lemma wt_eq_0 : eq (times padP (plus (plus (times Wb_0_0 F_0) (times Wb_0_1 F_1)) (times Wb_0_2 F_2))) wt_0 = true := by decide +kernel
lemma wt_nn_0 : nn wt_0 = true := by decide +kernel
lemma adj_eq_1_0 : eq (adjOut01 23 (adjIn01 11 W_1_0)) Wb_1_0 = true := by decide +kernel
lemma adj_eq_1_1 : eq (adjOut01 23 (adjIn01 11 W_1_1)) Wb_1_1 = true := by decide +kernel
lemma adj_eq_1_2 : eq (adjOut01 23 (adjIn01 11 W_1_2)) Wb_1_2 = true := by decide +kernel
lemma wt_eq_1 : eq (times padP (plus (plus (times Wb_1_0 F_0) (times Wb_1_1 F_1)) (times Wb_1_2 F_2))) wt_1 = true := by decide +kernel
lemma wt_nn_1 : nn wt_1 = true := by decide +kernel
end PentMix.Table.Param.Skew3.Box1
