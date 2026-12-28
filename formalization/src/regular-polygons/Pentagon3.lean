import Specification
import TestDual
import Transport
import Axis
import Fibres

/-! Exact three-marginal zero-sum coupling for every orientation. -/
noncomputable section
open MeasureTheory Set
namespace RegularMix.P5

theorem slice_test {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (hs : ∀ p ∈ region, ∀ q ∈ region, ∀ r ∈ region,
      p.1 + q.1 + r.1 = 3*m → p.2 + q.2 + r.2 = 0 → 0 ≤ F p + F q + F r) :
    0 ≤ ∫ p in region, F p := by
  rw [region_integral hF]
  apply mul_nonneg (by norm_num)
  apply horizontal_test (vertical_cont hF)
  intro x y z h
  have hc (u : ℝ) : Continuous (fun v : ℝ => F (u,v)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  apply fibre_test (hc x) (hc y) (hc z) h.triangle h.rot.triangle h.rot.rot.triangle
  intro u hu v hv w hw he
  exact hs (x,u) ⟨h.ix,hu⟩ (y,v) ⟨h.iy,hv⟩ (z,w) ⟨h.iz,hw⟩ h.sum he

theorem planar_test (θ : ℝ) : Dual.SingleTest (polygon 5 0 1 θ) (uniformOn (polygon 5 0 1 θ)) := by
  intro f hf
  rw [← place_law, integral_map (place_cont θ).measurable.aemeasurable
    (map_continuous f).aestronglyMeasurable, regionLaw, integral_smul_measure, smul_eq_mul]
  apply mul_nonneg ENNReal.toReal_nonneg
  apply slice_test ((map_continuous f).comp (place_cont θ))
  intro p hp q hq r hr hu hv
  exact hf _ ((place_mem θ p).mpr hp) _ ((place_mem θ q).mpr hq) _
    ((place_mem θ r).mpr hr) (place_sum θ _ _ _ _ _ _ hu hv)

end RegularMix.P5

namespace RegularMix

/-- There is one joint probability, all three pushforwards are exactly
normalized planar Lebesgue area, and the vector sum is zero almost surely. -/
theorem pentagon3 (θ : ℝ) : Joint (polygon 5 0 1 θ) 3 0 := by
  let _ := P5.pentagon_prob θ
  apply Dual.mixed_of_singleTest (P5.pentagon_compact θ) _ (P5.planar_test θ)
  intro f
  have hi : Integrable f (volume.restrict (polygon 5 0 1 θ)) :=
    (map_continuous f).continuousOn.integrableOn_compact (P5.pentagon_compact θ)
  exact hi.smul_measure (ENNReal.inv_ne_top.mpr (pentagon_area θ).2.1.ne')

theorem pentagon3_spec : Pentagon3Spec := fun θ => ⟨pentagon_area θ, pentagon3 θ⟩

/-- The same assertion evaluated on arbitrary Borel sets. -/
theorem pentagon3_borel (θ : ℝ) :
    AreaOK (polygon 5 0 1 θ) ∧
    ∃ μ : Measure (Fin 3 → E), IsProbabilityMeasure μ ∧
      (∀ (i : Fin 3) (B : Set E), MeasurableSet B →
        μ {x | x i ∈ B} = volume (B ∩ polygon 5 0 1 θ) / volume (polygon 5 0 1 θ)) ∧
      ∀ᵐ x ∂μ, ∑ i : Fin 3, x i = 0 := by
  obtain ⟨μ,hμ,he,hz⟩ := pentagon3 θ
  refine ⟨pentagon_area θ,μ,hμ,?_,hz⟩
  intro i B hB
  change μ ((fun x => x i) ⁻¹' B) = _
  rw [← Measure.map_apply (measurable_pi_apply i) hB, he i, uniformOn,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB, div_eq_mul_inv, mul_comm]

end RegularMix
