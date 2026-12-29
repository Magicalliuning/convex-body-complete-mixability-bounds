import TriBox1Data
noncomputable section
namespace PentMix.Table.Param.Skew3.Box1
open PentMix.Table.Param PentMix.Table.Param.Skew3 PentMix.Table.Param.Skew3.J1 Bi
lemma adj_eq_12_0 : eq (adjOut01 20 (adjIn01 10 W_12_0)) Wb_12_0 = true := by decide +kernel
lemma adj_eq_12_1 : eq (adjOut01 20 (adjIn01 10 W_12_1)) Wb_12_1 = true := by decide +kernel
lemma adj_eq_12_2 : eq (adjOut01 20 (adjIn01 10 W_12_2)) Wb_12_2 = true := by decide +kernel
lemma wt_eq_12 : eq (times padP (plus (plus (times Wb_12_0 F_0) (times Wb_12_1 F_1)) (times Wb_12_2 F_2))) wt_12 = true := by decide +kernel
lemma wt_nn_12 : nn wt_12 = true := by decide +kernel
lemma adj_eq_13_0 : eq (adjOut01 23 (adjIn01 11 W_13_0)) Wb_13_0 = true := by decide +kernel
lemma adj_eq_13_1 : eq (adjOut01 23 (adjIn01 11 W_13_1)) Wb_13_1 = true := by decide +kernel
lemma adj_eq_13_2 : eq (adjOut01 23 (adjIn01 11 W_13_2)) Wb_13_2 = true := by decide +kernel
lemma wt_eq_13 : eq (times padP (plus (plus (times Wb_13_0 F_0) (times Wb_13_1 F_1)) (times Wb_13_2 F_2))) wt_13 = true := by decide +kernel
lemma wt_nn_13 : nn wt_13 = true := by decide +kernel
end PentMix.Table.Param.Skew3.Box1
