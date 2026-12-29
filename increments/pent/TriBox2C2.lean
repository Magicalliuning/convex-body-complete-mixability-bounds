import TriBox2Data
noncomputable section
namespace PentMix.Table.Param.Skew3.Box2
open PentMix.Table.Param PentMix.Table.Param.Skew3 PentMix.Table.Param.Skew3.J0 Bi
lemma adj_eq_4_0 : eq (adjOut01 22 (adjIn1inf W_4_0)) Wb_4_0 = true := by decide +kernel
lemma adj_eq_4_1 : eq (adjOut01 22 (adjIn1inf W_4_1)) Wb_4_1 = true := by decide +kernel
lemma adj_eq_4_2 : eq (adjOut01 22 (adjIn1inf W_4_2)) Wb_4_2 = true := by decide +kernel
lemma adj_eq_4_3 : eq (adjOut01 22 (adjIn1inf W_4_3)) Wb_4_3 = true := by decide +kernel
lemma wt_eq_4 : eq (plus (plus (plus (times Wb_4_0 F_0) (times Wb_4_1 F_1)) (times Wb_4_2 F_2)) (times Wb_4_3 F_3)) wt_4 = true := by decide +kernel
lemma wt_nn_4 : nn wt_4 = true := by decide +kernel
lemma adj_eq_5_0 : eq (adjOut01 15 (adjIn1inf W_5_0)) Wb_5_0 = true := by decide +kernel
lemma adj_eq_5_1 : eq (adjOut01 15 (adjIn1inf W_5_1)) Wb_5_1 = true := by decide +kernel
lemma adj_eq_5_2 : eq (adjOut01 15 (adjIn1inf W_5_2)) Wb_5_2 = true := by decide +kernel
lemma adj_eq_5_3 : eq (adjOut01 15 (adjIn1inf W_5_3)) Wb_5_3 = true := by decide +kernel
lemma wt_eq_5 : eq (plus (plus (plus (times Wb_5_0 F_0) (times Wb_5_1 F_1)) (times Wb_5_2 F_2)) (times Wb_5_3 F_3)) wt_5 = true := by decide +kernel
lemma wt_nn_5 : nn wt_5 = true := by decide +kernel
end PentMix.Table.Param.Skew3.Box2
