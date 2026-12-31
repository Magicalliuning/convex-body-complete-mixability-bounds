import AreaLaw

/- Non-degenerate changes of coordinates. The factor multiplying area is
the same for both nested sets and cancels in the probability law. -/
noncomputable section
open MeasureTheory Set CentralInterval SquareFan
namespace ParaShell

abbrev Frame := Plane ≃ᴬ[ℝ] Plane

def linearPart (e : Frame) : Plane ≃L[ℝ] Plane :=
  e.toAffineEquiv.linear.toContinuousLinearEquiv

def jac (e : Frame) : ℝ := |LinearMap.det (e.toAffineEquiv.linear : Plane →ₗ[ℝ] Plane)|

lemma jac_pos (e : Frame) : 0 < jac e := abs_pos.mpr e.toAffineEquiv.linear.isUnit_det'.ne_zero

lemma frame_apply (e : Frame) (x : Plane) : e x = linearPart e x + e 0 := by
  have h := e.toAffineEquiv.map_vadd (0 : Plane) x
  change e (x+0) = linearPart e x + e 0 at h
  rwa [add_zero] at h

lemma volume_frame (e : Frame) (K : Set Plane) :
    volume (e '' K) = ENNReal.ofReal (jac e) * volume K := by
  have hh := unit_haar
  have he : (fun x => x + e 0) ⁻¹' (e '' K) = linearPart e '' K := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      refine ⟨y,hy,?_⟩
      rw [frame_apply] at h
      exact add_right_cancel h
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y,hy,frame_apply e y⟩
  rw [← measure_preimage_add_right volume (e 0) (e '' K),he]
  exact Measure.addHaar_image_continuousLinearEquiv volume (linearPart e) K

lemma area_frame (e : Frame) (K : Set Plane) : areaOf (e '' K) = jac e * areaOf K := by
  simp only [areaOf,measureReal_def,volume_frame,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (jac_pos e).le]

lemma frame_ratio (e : Frame) {K H : Set Plane}
    (h : 48*areaOf K ≤ 49*areaOf H) :
    48*areaOf (e '' K) ≤ 49*areaOf (e '' H) := by
  rw [area_frame,area_frame]
  linarith only [mul_le_mul_of_nonneg_left h (jac_pos e).le]

lemma frame_back (e : Frame) (K : Set Plane) : e.symm '' (e '' K) = K := by
  rw [image_image]
  simp only [ContinuousAffineEquiv.symm_apply_apply,image_id']

lemma frame_forth (e : Frame) (K : Set Plane) : e '' (e.symm '' K) = K := by
  rw [image_image]
  simp only [ContinuousAffineEquiv.apply_symm_apply,image_id']

lemma uniform_map (e : Frame) (K : Set Plane) : (uniformOn K).map e = uniformOn (e '' K) := by
  apply Measure.ext
  intro S hS
  have h₁ : ENNReal.ofReal (jac e) ≠ 0 := (ENNReal.ofReal_pos.mpr (jac_pos e)).ne'
  have h₂ : ENNReal.ofReal (jac e) ≠ ⊤ := ENNReal.ofReal_ne_top
  have he : S ∩ (e '' K) = e '' ((e ⁻¹' S) ∩ K) := by
    ext y
    constructor
    · rintro ⟨hs,x,hx,rfl⟩
      exact ⟨x,⟨hs,hx⟩,rfl⟩
    · rintro ⟨x,⟨hs,hx⟩,rfl⟩
      exact ⟨hs,x,hx,rfl⟩
  rw [Measure.map_apply e.continuous.measurable hS,uniformOn,uniformOn,Measure.smul_apply,
    Measure.smul_apply,smul_eq_mul,smul_eq_mul,Measure.restrict_apply hS,
    Measure.restrict_apply (e.continuous.measurable hS),he,volume_frame,volume_frame,
    ENNReal.mul_inv (.inl h₁) (.inl h₂)]
  symm
  rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel h₁ h₂,one_mul]

lemma center_map (e : Frame) {ν : Measure Plane} [IsProbabilityMeasure ν]
    (hi : Integrable (fun x : Plane => x) ν) : center (ν.map e) = e (center ν) := by
  have hL := ((linearPart e).integrable_comp_iff (φ := fun x : Plane => x)).mpr hi
  rw [center,integral_map e.continuous.measurable.aemeasurable
    (show Continuous (fun x : Plane => x) by fun_prop).aestronglyMeasurable]
  have he : (fun x => e x) = fun x => linearPart e x + e 0 := funext (frame_apply e)
  rw [he,integral_add hL (integrable_const _),integral_const,probReal_univ,one_smul,
    (linearPart e).integral_comp_comm (fun x : Plane => x),frame_apply e (center ν)]
  rfl

lemma uniform_int {K : Set Plane} (hc : IsCompact K) (ha : 0 < areaOf K) :
    Integrable (fun x : Plane => x) (uniformOn K) := by
  have := uniform_prob_of_pos ha
  have hi := continuous_id'.continuousOn.integrableOn_compact hc (μ := uniformOn K)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (uniform_mem hc.measurableSet)] at hi

lemma center_uniform_map (e : Frame) {K : Set Plane} (hc : IsCompact K) (ha : 0 < areaOf K) :
    center (uniformOn (e '' K)) = e (center (uniformOn K)) := by
  have := uniform_prob_of_pos ha
  rw [← uniform_map]
  exact center_map e (uniform_int hc ha)

end ParaShell
