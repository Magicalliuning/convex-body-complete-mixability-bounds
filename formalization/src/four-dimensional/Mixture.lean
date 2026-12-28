import ReserveBound

/-! The full mixture statement, including zero mass and the closed upper bound. -/
noncomputable section
open Set MeasureTheory FinanceSym3 Pointwise
namespace Reserve4

private lemma mixture_prob (μ σ : Measure Point) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure σ] {p : ℝ} (hp : 0 ≤ p) :
    IsProbabilityMeasure (ENNReal.ofReal (1/(1+p)) • (μ + ENNReal.ofReal p • σ)) := by
  constructor
  have hp1 : 0 < 1+p := by positivity
  rw [Measure.smul_apply,Measure.add_apply,Measure.smul_apply,measure_univ,measure_univ,
    smul_eq_mul,smul_eq_mul,mul_one,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one hp,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(1+p)),
    div_mul_cancel₀ 1 hp1.ne',ENNReal.ofReal_one]

private lemma mix_window (C : Set Point) (hC : IsConvexBody C)
    (hs : ∀ x, x ∈ C ↔ -x ∈ C) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/375000)
    (σ : Measure Point) [IsProbabilityMeasure σ] (hσ : ∀ᵐ x ∂σ, x ∈ outer C)
    (hz : (∫ x, x ∂σ) = 0) (n : ℕ) (hn : 5 ≤ n) (hn' : n < 2*5) :
    Joint n (ENNReal.ofReal (1/(1+p)) • (uniformOn C + ENNReal.ofReal p • σ)) := by
  let _ := uniform_prob hC
  let _ := mixture_prob (uniformOn C) σ hp
  apply joint_of_tests (by omega : 0 < n) (show IsCompact (outer C) from hC.1.smul _)
  intro f hf
  have hcore := core_nonneg hC hs (by omega : 2 ≤ n) hf
  have hb := reserve_bound hC hs σ hσ hz hn (by omega) hf
  rw [integral_smul_measure,integral_add_measure (f.integrable _)
    ((f.integrable σ).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
    ENNReal.toReal_ofReal hp,smul_eq_mul,smul_eq_mul]
  apply mul_nonneg ENNReal.toReal_nonneg
  have ha : 0 ≤ 1 - 375000*p := by linarith only [hp']
  linarith only [mul_nonneg hp hb,mul_nonneg ha hcore]

/-- For every centred Borel contaminant supported in the prescribed dilate and
every n at least five, a single joint probability works for all coordinates. -/
theorem symmetricCoreMixture (C : Set Point) (hC : IsConvexBody C)
    (hs : ∀ x, x ∈ C ↔ -x ∈ C) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/375000)
    (σ : Measure Point) [IsProbabilityMeasure σ]
    (hσ : ∀ᵐ x ∂σ, x ∈ (11/10 : ℝ) • C) (hz : (∫ x, x ∂σ) = 0)
    (n : ℕ) (hn : 5 ≤ n) :
    ∃ π : Measure (Fin n → Point), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun x => x i) =
        ENNReal.ofReal (1/(1+p)) • (uniformOn C + ENNReal.ofReal p • σ)) ∧
      ∀ᵐ x ∂π, ∑ i, x i = 0 :=
  joint_all_of_window (by decide : 0 < 5) (mix_window C hC hs p hp hp' σ hσ hz) n hn

end Reserve4
