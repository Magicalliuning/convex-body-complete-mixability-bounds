import TriBox2Data
noncomputable section
namespace PentMix.Table.Param.Skew3.Box2
open PentMix.Table.Param PentMix.Table.Param.Skew3 PentMix.Table.Param.Skew3.J0 Bi
lemma adj_eq_6_0 : eq (adjOut01 21 (adjIn1inf W_6_0)) Wb_6_0 = true := by decide +kernel
lemma adj_eq_6_1 : eq (adjOut01 21 (adjIn1inf W_6_1)) Wb_6_1 = true := by decide +kernel
lemma adj_eq_6_2 : eq (adjOut01 21 (adjIn1inf W_6_2)) Wb_6_2 = true := by decide +kernel
lemma adj_eq_6_3 : eq (adjOut01 21 (adjIn1inf W_6_3)) Wb_6_3 = true := by decide +kernel
lemma wt_eq_6 : eq (plus (plus (plus (times Wb_6_0 F_0) (times Wb_6_1 F_1)) (times Wb_6_2 F_2)) (times Wb_6_3 F_3)) wt_6 = true := by decide +kernel
lemma wt_nn_6 : nn wt_6 = true := by decide +kernel
lemma adj_eq_7_0 : eq (adjOut01 22 (adjIn1inf W_7_0)) Wb_7_0 = true := by decide +kernel
lemma adj_eq_7_1 : eq (adjOut01 22 (adjIn1inf W_7_1)) Wb_7_1 = true := by decide +kernel
lemma adj_eq_7_2 : eq (adjOut01 22 (adjIn1inf W_7_2)) Wb_7_2 = true := by decide +kernel
lemma adj_eq_7_3 : eq (adjOut01 22 (adjIn1inf W_7_3)) Wb_7_3 = true := by decide +kernel
lemma wt_eq_7 : eq (plus (plus (plus (times Wb_7_0 F_0) (times Wb_7_1 F_1)) (times Wb_7_2 F_2)) (times Wb_7_3 F_3)) wt_7 = true := by decide +kernel
lemma wt_nn_7 : nn wt_7 = true := by decide +kernel
end PentMix.Table.Param.Skew3.Box2
