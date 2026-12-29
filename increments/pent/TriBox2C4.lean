import TriBox2Data
noncomputable section
namespace PentMix.Table.Param.Skew3.Box2
open PentMix.Table.Param PentMix.Table.Param.Skew3 PentMix.Table.Param.Skew3.J0 Bi
lemma adj_eq_8_0 : eq (adjOut01 16 (adjIn1inf W_8_0)) Wb_8_0 = true := by decide +kernel
lemma adj_eq_8_1 : eq (adjOut01 16 (adjIn1inf W_8_1)) Wb_8_1 = true := by decide +kernel
lemma adj_eq_8_2 : eq (adjOut01 16 (adjIn1inf W_8_2)) Wb_8_2 = true := by decide +kernel
lemma adj_eq_8_3 : eq (adjOut01 16 (adjIn1inf W_8_3)) Wb_8_3 = true := by decide +kernel
lemma wt_eq_8 : eq (plus (plus (plus (times Wb_8_0 F_0) (times Wb_8_1 F_1)) (times Wb_8_2 F_2)) (times Wb_8_3 F_3)) wt_8 = true := by decide +kernel
lemma wt_nn_8 : nn wt_8 = true := by decide +kernel
lemma adj_eq_9_0 : eq (adjOut01 22 (adjIn1inf W_9_0)) Wb_9_0 = true := by decide +kernel
lemma adj_eq_9_1 : eq (adjOut01 22 (adjIn1inf W_9_1)) Wb_9_1 = true := by decide +kernel
lemma adj_eq_9_2 : eq (adjOut01 22 (adjIn1inf W_9_2)) Wb_9_2 = true := by decide +kernel
lemma adj_eq_9_3 : eq (adjOut01 22 (adjIn1inf W_9_3)) Wb_9_3 = true := by decide +kernel
lemma wt_eq_9 : eq (plus (plus (plus (times Wb_9_0 F_0) (times Wb_9_1 F_1)) (times Wb_9_2 F_2)) (times Wb_9_3 F_3)) wt_9 = true := by decide +kernel
lemma wt_nn_9 : nn wt_9 = true := by decide +kernel
end PentMix.Table.Param.Skew3.Box2
