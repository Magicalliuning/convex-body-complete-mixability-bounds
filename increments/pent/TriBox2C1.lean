import TriBox2Data
noncomputable section
namespace PentMix.Table.Param.Skew3.Box2
open PentMix.Table.Param PentMix.Table.Param.Skew3 PentMix.Table.Param.Skew3.J0 Bi
lemma adj_eq_2_0 : eq (adjOut01 12 (adjIn1inf W_2_0)) Wb_2_0 = true := by decide +kernel
lemma adj_eq_2_1 : eq (adjOut01 12 (adjIn1inf W_2_1)) Wb_2_1 = true := by decide +kernel
lemma adj_eq_2_2 : eq (adjOut01 12 (adjIn1inf W_2_2)) Wb_2_2 = true := by decide +kernel
lemma adj_eq_2_3 : eq (adjOut01 12 (adjIn1inf W_2_3)) Wb_2_3 = true := by decide +kernel
lemma wt_eq_2 : eq (plus (plus (plus (times Wb_2_0 F_0) (times Wb_2_1 F_1)) (times Wb_2_2 F_2)) (times Wb_2_3 F_3)) wt_2 = true := by decide +kernel
lemma wt_nn_2 : nn wt_2 = true := by decide +kernel
lemma adj_eq_3_0 : eq (adjOut01 22 (adjIn1inf W_3_0)) Wb_3_0 = true := by decide +kernel
lemma adj_eq_3_1 : eq (adjOut01 22 (adjIn1inf W_3_1)) Wb_3_1 = true := by decide +kernel
lemma adj_eq_3_2 : eq (adjOut01 22 (adjIn1inf W_3_2)) Wb_3_2 = true := by decide +kernel
lemma adj_eq_3_3 : eq (adjOut01 22 (adjIn1inf W_3_3)) Wb_3_3 = true := by decide +kernel
lemma wt_eq_3 : eq (plus (plus (plus (times Wb_3_0 F_0) (times Wb_3_1 F_1)) (times Wb_3_2 F_2)) (times Wb_3_3 F_3)) wt_3 = true := by decide +kernel
lemma wt_nn_3 : nn wt_3 = true := by decide +kernel
end PentMix.Table.Param.Skew3.Box2
