import ReflectionArea
import Mathlib.Analysis.Normed.Affine.ContinuousAffineMap

/- Auxiliary scope check for the two geometric corollaries. The Jacobian
   calculation of item 20 is used here on the Euclidean plane, for arbitrary
   sets, with the Borel joint law transported coordinate by coordinate. -/
noncomputable section
open Set MeasureTheory FinanceSym3 OddCritical Pointwise
namespace PlanarReserve

variable {K : Set E} {n : ℕ}

def jac (e : E ≃ᵃ[ℝ] E) := |LinearMap.det (e.linear : E →ₗ[ℝ] E)|

theorem affine_apply (e : E ≃ᵃ[ℝ] E) (x : E) : e x = e.linear x + e 0 := by
  have h := e.map_vadd (0:E) x
  change e (x+0) = e.linear x+e 0 at h
  rwa [add_zero] at h

theorem affine_volume (e : E ≃ᵃ[ℝ] E) (K : Set E) :
    volume (e '' K) = ENNReal.ofReal (jac e) * volume K := by
  have he : (fun x => x + e 0) ⁻¹' (e '' K) = e.linear '' K := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      refine ⟨y,hy,?_⟩
      rw [affine_apply] at h
      exact add_right_cancel h
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y,hy,affine_apply e y⟩
  rw [← measure_preimage_add_right volume (e 0) (e '' K),he]
  exact Measure.addHaar_image_continuousLinearEquiv volume e.linear.toContinuousLinearEquiv K

theorem affine_meas (e : E ≃ᵃ[ℝ] E) (hK : NullMeasurableSet K volume) :
    NullMeasurableSet (e '' K) volume := by
  have he (S : Set E) : e.symm ⁻¹' S = e '' S := by
    ext y
    constructor
    · intro h
      exact ⟨e.symm y,h,e.apply_symm_apply _⟩
    · rintro ⟨x,hx,rfl⟩
      change e.symm (e x) ∈ S
      rwa [e.symm_apply_apply]
  have hem : MeasurableEmbedding e.symm :=
    (AffineEquiv.toContinuousAffineEquiv e.symm).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hm : Measure.QuasiMeasurePreserving e.symm volume volume := by
    refine ⟨hem.measurable,?_⟩
    intro S hS
    rw [hem.map_apply,he,affine_volume,hS,mul_zero]
  rw [← he]
  exact hK.preimage hm

theorem affine_uniform (e : E ≃ᵃ[ℝ] E) (K : Set E) :
    (uniformOn K).map e = uniformOn (e '' K) := by
  apply Measure.ext
  intro S hS
  have hp : 0 < jac e := abs_pos.mpr e.linear.isUnit_det'.ne_zero
  have h₁ := (ENNReal.ofReal_pos.mpr hp).ne'
  have h₂ : ENNReal.ofReal (jac e) ≠ ⊤ := ENNReal.ofReal_ne_top
  have he : S ∩ (e '' K) = e '' ((e ⁻¹' S) ∩ K) := by
    ext y
    constructor
    · rintro ⟨hs,x,hx,rfl⟩
      exact ⟨x,⟨hs,hx⟩,rfl⟩
    · rintro ⟨x,⟨hs,hx⟩,rfl⟩
      exact ⟨hs,x,hx,rfl⟩
  have hm := e.continuous_of_finiteDimensional.measurable
  rw [Measure.map_apply hm hS,uniformOn,uniformOn,Measure.smul_apply,Measure.smul_apply,
    smul_eq_mul,smul_eq_mul,Measure.restrict_apply hS,Measure.restrict_apply (hm hS),
    he,affine_volume,affine_volume,ENNReal.mul_inv (.inl h₁) (.inl h₂)]
  symm
  rw [mul_mul_mul_comm,ENNReal.inv_mul_cancel h₁ h₂,one_mul]

def AffineLaw (e : E ≃ᵃ[ℝ] E) (K : Set E) (n : ℕ) : Prop :=
  ∃ π : Measure (Fin n → E), IsProbabilityMeasure π ∧
    (∀ i, π.map (fun v => v i) = uniformOn (e '' K)) ∧
    ∀ᵐ v ∂π, ∑ i, v i = n • e 0

theorem affine_joint (e : E ≃ᵃ[ℝ] E) (h : Joint n (uniformOn K)) : AffineLaw e K n := by
  obtain ⟨π,hπ,hm,hz⟩ := h
  let T := fun v : Fin n → E => fun i => e (v i)
  have he := e.continuous_of_finiteDimensional.measurable
  have ht : Measurable T := measurable_pi_lambda _ fun i => he.comp (measurable_pi_apply i)
  refine ⟨π.map T,Measure.isProbabilityMeasure_map ht.aemeasurable,?_,?_⟩
  · intro i
    rw [Measure.map_map (measurable_pi_apply i) ht]
    change π.map (e ∘ (fun v => v i)) = _
    rw [← Measure.map_map he (measurable_pi_apply i),hm,affine_uniform]
  · rw [ae_map_iff ht.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
    filter_upwards [hz] with v hv
    change ∑ i, e (v i) = _
    simp only [affine_apply e (v _),Finset.sum_add_distrib,← map_sum,hv,map_zero,zero_add,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin]

theorem affineSandwich (C : Set E) (hC : IsConvexBody C)
    (hs : ∀ x, x ∈ C ↔ -x ∈ C) (K : Set E)
    (hK : NullMeasurableSet K volume) (hb : Bornology.IsBounded K)
    (hz : (∫ x, x ∂uniformOn K) = 0)
    (hsub : C ⊆ K) (hout : K ⊆ (1001/1000:ℝ) • C)
    (e : E ≃ᵃ[ℝ] E) (n : ℕ) (hn : 3 ≤ n) :
    NullMeasurableSet (e '' K) volume ∧ AffineLaw e K n :=
  ⟨affine_meas e hK,affine_joint e
    (measurableSandwich C hC hs K hK hb hz hsub hout n hn)⟩

theorem affineReflection (K : Set E) (hK : IsConvexBody K)
    (hz : (∫ x, x ∂uniformOn K) = 0)
    (harea : (556/557:ℝ) * volume.real K ≤ volume.real (K ∩ -K))
    (e : E ≃ᵃ[ℝ] E) (n : ℕ) (hn : 3 ≤ n) : AffineLaw e K n :=
  affine_joint e (reflectionArea K hK hz harea n hn)

end PlanarReserve
