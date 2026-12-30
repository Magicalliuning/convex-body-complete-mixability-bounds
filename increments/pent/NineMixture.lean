import PentNine

/-! Explicit contamination at the lower endpoint. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Nine
open OMA.S_finance_convex_body_complete_mixability (CompletelyMixable)

theorem one_in_thirty_six {P : Set E} (hp : IsPentagon P)
    {ν : Measure E} [IsProbabilityMeasure ν] (hs : ∀ᵐ x ∂ν, x ∈ P)
    (hc : (∫ x, x ∂ν) = centroid P) :
    CompletelyMixable 9 (ENNReal.ofReal (35/36) • uniformOn P + ENNReal.ofReal (1/36) • ν) := by
  let μ := ENNReal.ofReal (35/36) • uniformOn P + ENNReal.ofReal (1/36) • ν
  let _ := uniform_probability hp
  let _ : IsProbabilityMeasure μ := by
    constructor
    simp only [μ,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 35/36) (by norm_num : (0:ℝ) ≤ 1/36),
      show (35/36:ℝ) + 1/36 = 1 by norm_num,ENNReal.ofReal_one]
  have hm : ∀ᵐ x ∂μ, x ∈ P := by
    unfold μ
    rw [ae_iff,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
      ae_iff.mp (Pair.uniform_ae hp),ae_iff.mp hs,smul_zero,smul_zero,add_zero]
  have he : (∫ x, x ∂μ) = centroid P := by
    have hU : Integrable (fun x : E => x) (uniformOn P) := integrable_unif hp continuous_id
    have hν : Integrable (fun x : E => x) ν := on_support hp hs continuous_id
    unfold μ
    rw [integral_add_measure (hU.smul_measure ENNReal.ofReal_ne_top)
      (hν.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_ofReal (by norm_num),hc]
    change (35/36:ℝ) • centroid P + (1/36:ℝ) • centroid P = centroid P
    rw [← add_smul,show (35/36:ℝ)+1/36=1 by norm_num,one_smul]
  refine robust hp (n:=9) le_rfl hm he ?_
  change ENNReal.ofReal (35 / (4 * ((9:ℕ):ℝ))) • uniformOn P ≤ μ
  rw [show 35 / (4 * ((9:ℕ):ℝ)) = 35/36 by norm_num]
  unfold μ
  refine Measure.le_iff.mpr ?_
  intro B _
  rw [Measure.add_apply]
  exact le_add_right le_rfl

#check @one_in_thirty_six
#print axioms PentMix.Table.Nine.one_in_thirty_six

end PentMix.Table.Nine
