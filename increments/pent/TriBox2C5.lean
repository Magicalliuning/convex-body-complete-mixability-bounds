import TriBox2Data
noncomputable section
namespace PentMix.Table.Param.Skew3.Box2
open PentMix.Table.Param PentMix.Table.Param.Skew3 PentMix.Table.Param.Skew3.J0 Bi
lemma adj_eq_10_0 : eq (adjOut01 22 (adjIn1inf W_10_0)) Wb_10_0 = true := by decide +kernel
lemma adj_eq_10_1 : eq (adjOut01 22 (adjIn1inf W_10_1)) Wb_10_1 = true := by decide +kernel
lemma adj_eq_10_2 : eq (adjOut01 22 (adjIn1inf W_10_2)) Wb_10_2 = true := by decide +kernel
lemma adj_eq_10_3 : eq (adjOut01 22 (adjIn1inf W_10_3)) Wb_10_3 = true := by decide +kernel
lemma wt_eq_10 : eq (plus (plus (plus (times Wb_10_0 F_0) (times Wb_10_1 F_1)) (times Wb_10_2 F_2)) (times Wb_10_3 F_3)) wt_10 = true := by decide +kernel
lemma wt_nn_10 : nn wt_10 = true := by decide +kernel
lemma adj_eq_11_0 : eq (adjOut01 19 (adjIn1inf W_11_0)) Wb_11_0 = true := by decide +kernel
lemma adj_eq_11_1 : eq (adjOut01 19 (adjIn1inf W_11_1)) Wb_11_1 = true := by decide +kernel
lemma adj_eq_11_2 : eq (adjOut01 19 (adjIn1inf W_11_2)) Wb_11_2 = true := by decide +kernel
lemma adj_eq_11_3 : eq (adjOut01 19 (adjIn1inf W_11_3)) Wb_11_3 = true := by decide +kernel
lemma wt_eq_11 : eq (plus (plus (plus (times Wb_11_0 F_0) (times Wb_11_1 F_1)) (times Wb_11_2 F_2)) (times Wb_11_3 F_3)) wt_11 = true := by decide +kernel
lemma wt_nn_11 : nn wt_11 = true := by decide +kernel
end PentMix.Table.Param.Skew3.Box2
