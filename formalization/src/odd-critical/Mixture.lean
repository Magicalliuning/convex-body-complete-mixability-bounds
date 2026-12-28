import ReserveBound

/-! The full mixture statement, including zero mass and the closed upper bound. -/
noncomputable section
open Set MeasureTheory FinanceSym3 Pointwise
namespace OddCritical

private lemma mixture_prob {d : ℕ} (μ σ : Measure (Point d)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure σ] {p : ℝ} (hp : 0 ≤ p) :
    IsProbabilityMeasure (ENNReal.ofReal (1/(1+p)) • (μ + ENNReal.ofReal p • σ)) := by
  constructor
  have hp1 : 0 < 1+p := by positivity
  rw [Measure.smul_apply,Measure.add_apply,Measure.smul_apply,measure_univ,measure_univ,
    smul_eq_mul,smul_eq_mul,mul_one,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one hp,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(1+p)),
    div_mul_cancel₀ 1 hp1.ne',ENNReal.ofReal_one]

/-- The section 4 mixture at the critical count. The contaminant may have
atoms. The weight ranges over the whole closed interval. -/
theorem oddCriticalMixture (d : ℕ) (ho : Odd d) (hd : 3 ≤ d)
    (C : Set (Point d)) (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / L d)
    (σ : Measure (Point d)) [IsProbabilityMeasure σ]
    (hσ : ∀ᵐ x ∂σ, x ∈ (11/10 : ℝ) • C) (hz : (∫ x, x ∂σ) = 0) :
    ∃ π : Measure (Fin (d+1) → Point d), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun x => x i) =
        ENNReal.ofReal (1/(1+p)) • (uniformOn C + ENNReal.ofReal p • σ)) ∧
      ∀ᵐ x ∂π, ∑ i, x i = 0 := by
  let _ := uniform_prob hC
  let _ := mixture_prob (uniformOn C) σ hp
  apply joint_of_tests (Nat.succ_pos d) (show IsCompact (outer C) from hC.1.smul _)
  intro f hf
  have hcore := core_nonneg hC hs (by omega : 2 ≤ d+1) hf
  have hb := reserve_bound hd ho hC hs σ hσ hz hf
  rw [integral_smul_measure,integral_add_measure (f.integrable _)
    ((f.integrable σ).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
    ENNReal.toReal_ofReal hp,smul_eq_mul,smul_eq_mul]
  apply mul_nonneg ENNReal.toReal_nonneg
  have ha : 0 ≤ 1 - p * L d := sub_nonneg.mpr ((le_div_iff₀ (L_pos hd)).mp hp')
  linarith only [mul_nonneg hp hb,mul_nonneg ha hcore]

end OddCritical
