import AreaLaw

noncomputable section
open MeasureTheory Set CentralInterval SquareFan
namespace ParaShell

variable {η : Measure Plane} {F : Plane → ℝ} {ρ : ℝ}

lemma adjusted_integral [IsFiniteMeasure η] (hs : ∀ᵐ x ∂η, x ∈ Big)
    (hz : center η = 0) (hc : Continuous F) (k a b : ℝ) :
    (∫ x, adjusted F k a b x ∂η) = (∫ x, F x ∂η) + η.real univ * (k*av F) := by
  have hi := box_int hs (show Continuous (fun x : Plane => x) by fun_prop)
  have hx : (∫ x, x.1 ∂η) = 0 := (fst_integral hi).symm.trans (congrArg Prod.fst hz)
  have hy : (∫ x, x.2 ∂η) = 0 := (snd_integral hi).symm.trans (congrArg Prod.snd hz)
  have i₁ : Integrable (fun x => F x + k*av F) η := (box_int hs hc).add (integrable_const _)
  have i₂ : Integrable (fun x : Plane => a*x.1) η := hi.fst.const_mul _
  have i₃ : Integrable (fun x : Plane => b*x.2) η := hi.snd.const_mul _
  unfold adjusted
  rw [integral_sub i₁ (show Integrable (fun x : Plane => a*x.1+b*x.2) η from i₂.add i₃),integral_add (box_int hs hc) (integrable_const _),
    integral_const,smul_eq_mul,integral_add i₂ i₃,integral_const_mul,integral_const_mul,hx,hy]
  ring

lemma minor_integral [IsProbabilityMeasure η] (hs : ∀ᵐ x ∂η, x ∈ Big) (hz : center η = 0)
    (hc : Continuous F) (h : Minor F) : 0 ≤ (∫ x, F x ∂η) + 48*av F := by
  obtain ⟨a,b,hab⟩ := h.2
  have hg : 0 ≤ ∫ x, adjusted F 48 a b x ∂η :=
    integral_nonneg_of_ae (hs.mono (fun x hx => sub_nonneg.mpr (hab x hx)))
  rwa [adjusted_integral hs hz hc,probReal_univ,one_mul] at hg

/-- The added probability need not have a density. -/
def mixture (ρ : ℝ) (η : Measure Plane) : Measure Plane :=
  ENNReal.ofReal (1+ρ)⁻¹ • (uniformOn Q + ENNReal.ofReal ρ • η)

lemma mixture_prob [IsProbabilityMeasure η] (hρ : 0 ≤ ρ) :
    IsProbabilityMeasure (mixture ρ η) := by
  constructor
  rw [mixture,uniform_square,Measure.smul_apply,smul_eq_mul,Measure.add_apply,
    Measure.smul_apply,smul_eq_mul,measure_univ,measure_univ,mul_one,
    ← ENNReal.ofReal_one,← ENNReal.ofReal_add (by norm_num) hρ,
    ← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one]

lemma mix_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Plane → E} [IsProbabilityMeasure η] (hρ : 0 ≤ ρ)
    (hs : ∀ᵐ x ∂η, x ∈ Big) (hc : Continuous G) :
    (∫ x, G x ∂mixture ρ η) =
      (1+ρ)⁻¹ • ((∫ x, G x ∂uniformQ) + ρ • ∫ x, G x ∂η) := by
  rw [mixture,uniform_square,integral_smul_measure,
    integral_add_measure (box_int (r := 1) square_mem hc)
      ((box_int hs hc).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,ENNReal.toReal_ofReal hρ,ENNReal.toReal_ofReal (by positivity)]

lemma mix_center [IsProbabilityMeasure η] (hρ : 0 ≤ ρ)
    (hs : ∀ᵐ x ∂η, x ∈ Big) (hz : center η = 0) : center (mixture ρ η) = 0 := by
  rw [center,mix_integral hρ hs continuous_id']
  change (1+ρ)⁻¹ • (center uniformQ + ρ • center η) = 0
  rw [square_center,hz,smul_zero,add_zero,smul_zero]

lemma square_bound_test [IsProbabilityMeasure η] (hρ : 0 ≤ ρ) (hr : ρ ≤ 1/56)
    (hs : ∀ᵐ x ∂η, x ∈ Big) (hz : center η = 0) (hc : Continuous F) (h : Minor F) :
    0 ≤ ∫ x, F x ∂mixture ρ η := by
  rw [mix_integral hρ hs hc,smul_eq_mul,smul_eq_mul,← av_eq hc]
  apply mul_nonneg (by positivity)
  linarith only [mul_nonneg hρ (minor_integral hs hz hc h),mul_nonneg
    (show 0 ≤ 1-48*ρ by linarith) h.1]

/-- The square with an arbitrary centred Borel perturbation. -/
theorem squareMixture (ρ : ℝ) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1/56)
    (η : Measure Plane) [IsProbabilityMeasure η]
    (hs : ∀ᵐ x ∂η, x ∈ boxQ (11/10)) (hz : center η = 0) :
    ∀ n : ℕ, 3 ≤ n → CompletelyMixable n (mixture ρ η) := by
  intro n hn
  have := mixture_prob (η := η) hρ
  rw [CompletelyMixable,mix_center hρ hs hz,smul_zero]
  exact joint_all _ (fun _ hc h => square_bound_test hρ hr hs hz hc h) n hn

end ParaShell
