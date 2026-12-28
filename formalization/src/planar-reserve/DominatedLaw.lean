import PlanarMixture
import Mathlib.MeasureTheory.Measure.Sub

/- Subtract only after proving the measure inequality. The resulting
   remainder is positive, supported, and centred, even for singular ν. -/
noncomputable section
open Set MeasureTheory FinanceSym3 OddCritical Pointwise
namespace PlanarReserve

variable {C : Set E} {a p : ℝ} {ν : Measure E}

theorem scale_mono {μ ρ : Measure E} (h : μ ≤ ρ) (c : ENNReal) : c • μ ≤ c • ρ := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_right (Measure.le_iff.mp h s hs) _

theorem decompose (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ a • C) (hz : (∫ x, x ∂ν) = 0)
    (hp : 0 < p) (hdom : uniformOn C ≤ ENNReal.ofReal (1+p) • ν) :
    ∃ σ : Measure E, IsProbabilityMeasure σ ∧ (∀ᵐ x ∂σ, x ∈ a • C) ∧
      (∫ x, x ∂σ) = 0 ∧
      ENNReal.ofReal (1/(1+p)) • (uniformOn C + ENNReal.ofReal p • σ) = ν := by
  let _ := uniform_prob hC
  let τ := ENNReal.ofReal (1+p) • ν - uniformOn C
  have htop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have he : τ + uniformOn C = ENNReal.ofReal (1+p) • ν := Measure.sub_add_cancel_of_le hdom
  have hmass : τ univ = ENNReal.ofReal p := by
    apply (ENNReal.add_left_inj ENNReal.one_ne_top).mp
    have h := congrArg (fun μ : Measure E => μ univ) he
    simp only [Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one,
      ENNReal.ofReal_add zero_le_one hp.le,ENNReal.ofReal_one] at h
    exact h.trans (add_comm _ _)
  have ht : ∀ᵐ x ∂τ, x ∈ a • C :=
    (ae_mono (show τ ≤ ENNReal.ofReal (1+p) • ν from Measure.sub_le))
      (Measure.ae_smul_measure hν _)
  have hfin : IsFiniteMeasure τ := ⟨hmass.trans_lt (lt_top_iff_ne_top.mpr htop)⟩
  have hzero : (∫ x, x ∂τ) = 0 := by
    have h := congrArg (fun μ : Measure E => ∫ x, x ∂μ) he
    change (∫ x, x ∂(τ + uniformOn C)) = ∫ x, x ∂(ENNReal.ofReal (1+p) • ν) at h
    rw [integral_add_measure (compact_integrable (hC.1.smul a) ht continuous_id')
      (compact_integrable hC.1 (uniform_mem hC) continuous_id'),uniform_center hC hs,
      add_zero,integral_smul_measure,hz,smul_zero] at h
    exact h
  have hn : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  refine ⟨(ENNReal.ofReal p)⁻¹ • τ,⟨?_⟩,Measure.ae_smul_measure ht _,?_,?_⟩
  · rw [Measure.smul_apply,smul_eq_mul,hmass,ENNReal.inv_mul_cancel hn htop]
  · rw [integral_smul_measure,hzero,smul_zero]
  · have hp' : 0 < 1+p := by positivity
    rw [smul_smul,ENNReal.mul_inv_cancel hn htop,one_smul,add_comm (uniformOn C) τ,he,smul_smul,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(1+p)),div_mul_cancel₀ _ hp'.ne',
      ENNReal.ofReal_one,one_smul]

theorem joint_of_domination (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (ha : 1 ≤ a) (ha' : a < 2) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ a • C) (hz : (∫ x, x ∂ν) = 0)
    (hp : 0 < p) (hp' : p ≤ 25*(1-a/2)^2/3026)
    (hdom : uniformOn C ≤ ENNReal.ofReal (1+p) • ν) (n : ℕ) (hn : 3 ≤ n) :
    Joint n ν := by
  obtain ⟨σ,hprob,hσ,hmean,he⟩ := decompose hC hs hν hz hp hdom
  rw [← he]
  exact planarMixture C hC hs a ha ha' σ hσ hmean p hp.le hp' n hn

theorem dominatedLaw (C : Set E) (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (ν : Measure E) [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ C)
    (hz : (∫ x, x ∂ν) = 0)
    (hdom : ENNReal.ofReal (12104/12129) • uniformOn C ≤ ν)
    (n : ℕ) (hn : 3 ≤ n) :
    ∃ π : Measure (Fin n → E), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun v => v i) = ν) ∧ ∀ᵐ v ∂π, ∑ i, v i = 0 := by
  have hd := scale_mono hdom (ENNReal.ofReal (1+25/12104))
  rw [smul_smul,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1+25/12104),
    show (1+25/12104:ℝ)*(12104/12129)=1 by norm_num,ENNReal.ofReal_one,one_smul] at hd
  exact joint_of_domination hC hs (a := 1) le_rfl (by norm_num) (by simpa)
    hz (by norm_num : (0:ℝ) < 25/12104) (by norm_num) hd n hn

end PlanarReserve
