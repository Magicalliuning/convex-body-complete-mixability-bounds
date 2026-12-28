import ThreeRows
import FourFive

/- First main statement. The added weight is the mass before division by
   1+p. The positive representation constructs a single joint Borel law. -/
noncomputable section
open Set MeasureTheory FinanceSym3 OddCritical Pointwise
namespace PlanarReserve

theorem mixture_prob (μ σ : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure σ] {p : ℝ} (hp : 0 ≤ p) :
    IsProbabilityMeasure (ENNReal.ofReal (1/(1+p)) • (μ + ENNReal.ofReal p • σ)) := by
  constructor
  have hp1 : 0 < 1+p := by positivity
  rw [Measure.smul_apply,Measure.add_apply,Measure.smul_apply,measure_univ,measure_univ,
    smul_eq_mul,smul_eq_mul,mul_one,← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one hp,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(1+p)),
    div_mul_cancel₀ 1 hp1.ne',ENNReal.ofReal_one]

theorem cost_recip {a : ℝ} (ha : a < 2) :
    25*(1-a/2)^2/3026 = 1 / cost a := by
  have hs := slack_pos ha
  change 25*(slack a)^2/3026 = _
  unfold cost density
  field_simp

theorem mix_window (C : Set E) (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (a : ℝ) (ha : 1 ≤ a) (ha' : a < 2)
    (σ : Measure E) [IsProbabilityMeasure σ]
    (hσ : ∀ᵐ x ∂σ, x ∈ a • C) (hz : (∫ x, x ∂σ) = 0)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 25*(1-a/2)^2/3026)
    (n : ℕ) (hn : 3 ≤ n) (hn' : n < 2*3) :
    Joint n (ENNReal.ofReal (1/(1+p)) • (uniformOn C + ENNReal.ofReal p • σ)) := by
  let _ := uniform_prob hC
  let _ := mixture_prob (uniformOn C) σ hp
  apply joint_of_tests (by omega : 0 < n) (show IsCompact (a • C) from hC.1.smul _)
  intro f hf
  have hu := core_nonneg hC hs (core_sub hC hs ha) (by omega : 2 ≤ n) hf
  have hb : 0 ≤ (∫ x, f x ∂σ) + cost a * ∫ u, f u ∂uniformOn C := by
    by_cases h : n = 3
    · subst n
      exact three_bound hC hs ha ha' hf σ hσ hz
    exact four_five_bound hC hs ha ha' (by omega : 4 ≤ n) (by omega) hf σ hσ hz
  rw [integral_smul_measure,integral_add_measure (f.integrable _)
    ((f.integrable σ).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
    ENNReal.toReal_ofReal hp,smul_eq_mul,smul_eq_mul]
  apply mul_nonneg ENNReal.toReal_nonneg
  rw [cost_recip ha'] at hp'
  have he : 0 ≤ 1 - p * cost a := sub_nonneg.mpr ((le_div_iff₀ (cost_pos ha')).mp hp')
  linarith only [mul_nonneg hp hb,mul_nonneg he hu]

theorem planarMixture (C : Set E) (hC : IsConvexBody C)
    (hs : ∀ x, x ∈ C ↔ -x ∈ C) (a : ℝ) (ha : 1 ≤ a) (ha' : a < 2)
    (σ : Measure E) [IsProbabilityMeasure σ]
    (hσ : ∀ᵐ x ∂σ, x ∈ a • C) (hz : (∫ x, x ∂σ) = 0)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 25*(1-a/2)^2/3026)
    (n : ℕ) (hn : 3 ≤ n) :
    ∃ π : Measure (Fin n → E), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun v => v i) =
        ENNReal.ofReal (1/(1+p)) • (uniformOn C + ENNReal.ofReal p • σ)) ∧
      ∀ᵐ v ∂π, ∑ i, v i = 0 :=
  joint_all_of_window (by decide : 0 < 3) (mix_window C hC hs a ha ha' σ hσ hz p hp hp') n hn

end PlanarReserve
