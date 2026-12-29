import TriBox2Data
noncomputable section
namespace PentMix.Table.Param.Skew3.Box2
open PentMix.Table.Param PentMix.Table.Param.Skew3 PentMix.Table.Param.Skew3.J0 Bi
lemma adj_eq_14_0 : eq (adjOut01 21 (adjIn1inf W_14_0)) Wb_14_0 = true := by decide +kernel
lemma adj_eq_14_1 : eq (adjOut01 21 (adjIn1inf W_14_1)) Wb_14_1 = true := by decide +kernel
lemma adj_eq_14_2 : eq (adjOut01 21 (adjIn1inf W_14_2)) Wb_14_2 = true := by decide +kernel
lemma adj_eq_14_3 : eq (adjOut01 21 (adjIn1inf W_14_3)) Wb_14_3 = true := by decide +kernel
lemma wt_eq_14 : eq (plus (plus (plus (times Wb_14_0 F_0) (times Wb_14_1 F_1)) (times Wb_14_2 F_2)) (times Wb_14_3 F_3)) wt_14 = true := by decide +kernel
lemma wt_nn_14 : nn wt_14 = true := by decide +kernel
lemma adj_eq_15_0 : eq (adjOut01 22 (adjIn1inf W_15_0)) Wb_15_0 = true := by decide +kernel
lemma adj_eq_15_1 : eq (adjOut01 22 (adjIn1inf W_15_1)) Wb_15_1 = true := by decide +kernel
lemma adj_eq_15_2 : eq (adjOut01 22 (adjIn1inf W_15_2)) Wb_15_2 = true := by decide +kernel
lemma adj_eq_15_3 : eq (adjOut01 22 (adjIn1inf W_15_3)) Wb_15_3 = true := by decide +kernel
lemma wt_eq_15 : eq (plus (plus (plus (times Wb_15_0 F_0) (times Wb_15_1 F_1)) (times Wb_15_2 F_2)) (times Wb_15_3 F_3)) wt_15 = true := by decide +kernel
lemma wt_nn_15 : nn wt_15 = true := by decide +kernel
end PentMix.Table.Param.Skew3.Box2
