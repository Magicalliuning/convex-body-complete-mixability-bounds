import TriBox1Data
noncomputable section
namespace PentMix.Table.Param.Skew3.Box1
open PentMix.Table.Param PentMix.Table.Param.Skew3 PentMix.Table.Param.Skew3.J1 Bi
lemma adj_eq_16_0 : eq (adjOut01 23 (adjIn01 11 W_16_0)) Wb_16_0 = true := by decide +kernel
lemma adj_eq_16_1 : eq (adjOut01 23 (adjIn01 11 W_16_1)) Wb_16_1 = true := by decide +kernel
lemma adj_eq_16_2 : eq (adjOut01 23 (adjIn01 11 W_16_2)) Wb_16_2 = true := by decide +kernel
lemma wt_eq_16 : eq (times padP (plus (plus (times Wb_16_0 F_0) (times Wb_16_1 F_1)) (times Wb_16_2 F_2))) wt_16 = true := by decide +kernel
lemma wt_nn_16 : nn wt_16 = true := by decide +kernel
end PentMix.Table.Param.Skew3.Box1
