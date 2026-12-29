import TriBox2Data
noncomputable section
namespace PentMix.Table.Param.Skew3.Box2
open PentMix.Table.Param PentMix.Table.Param.Skew3 PentMix.Table.Param.Skew3.J0 Bi
lemma adj_eq_16_0 : eq (adjOut01 22 (adjIn1inf W_16_0)) Wb_16_0 = true := by decide +kernel
lemma adj_eq_16_1 : eq (adjOut01 22 (adjIn1inf W_16_1)) Wb_16_1 = true := by decide +kernel
lemma adj_eq_16_2 : eq (adjOut01 22 (adjIn1inf W_16_2)) Wb_16_2 = true := by decide +kernel
lemma adj_eq_16_3 : eq (adjOut01 22 (adjIn1inf W_16_3)) Wb_16_3 = true := by decide +kernel
lemma wt_eq_16 : eq (plus (plus (plus (times Wb_16_0 F_0) (times Wb_16_1 F_1)) (times Wb_16_2 F_2)) (times Wb_16_3 F_3)) wt_16 = true := by decide +kernel
lemma wt_nn_16 : nn wt_16 = true := by decide +kernel
lemma adj_eq_17_0 : eq (adjOut01 22 (adjIn1inf W_17_0)) Wb_17_0 = true := by decide +kernel
lemma adj_eq_17_1 : eq (adjOut01 22 (adjIn1inf W_17_1)) Wb_17_1 = true := by decide +kernel
lemma adj_eq_17_2 : eq (adjOut01 22 (adjIn1inf W_17_2)) Wb_17_2 = true := by decide +kernel
lemma adj_eq_17_3 : eq (adjOut01 22 (adjIn1inf W_17_3)) Wb_17_3 = true := by decide +kernel
lemma wt_eq_17 : eq (plus (plus (plus (times Wb_17_0 F_0) (times Wb_17_1 F_1)) (times Wb_17_2 F_2)) (times Wb_17_3 F_3)) wt_17 = true := by decide +kernel
lemma wt_nn_17 : nn wt_17 = true := by decide +kernel
end PentMix.Table.Param.Skew3.Box2
