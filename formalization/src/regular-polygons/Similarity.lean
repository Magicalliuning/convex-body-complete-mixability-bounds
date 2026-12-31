import Plane
import JoinBlocks
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Transport of the normalized area and prescribed sum. Identification of
the centroid uses the integral of the joint coordinate sum, as in the
project's Quadrature.forced_sum. -/
noncomputable section
open MeasureTheory Set
namespace RegularMix.Rest

lemma uniform_prob {P : Set E} (h : AreaOK P) : IsProbabilityMeasure (uniformOn P) := by
  constructor
  rw [uniformOn, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel h.2.1.ne' h.2.2.ne]

lemma map_area {X : Type} [MeasurableSpace X] (μ : Measure X) {P : Set X} {Q : Set E}
    (hq : MeasurableSet Q) (hp : 0 < μ P) (ht : μ P < ⊤) (F : X → E) (hf : Measurable F)
    (he : F ⁻¹' Q = P) (ha : ∃ b : ENNReal, μ.map F = b • volume) :
    ((μ P)⁻¹ • μ.restrict P).map F = uniformOn Q := by
  obtain ⟨b,hb⟩ := ha
  have hprob : IsProbabilityMeasure ((μ P)⁻¹ • μ.restrict P) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hp.ne' ht.ne]
  have eq : (μ.restrict P).map F = (μ.map F).restrict Q := by
    rw [Measure.restrict_map hf hq, he]
  have h := (Measure.isProbabilityMeasure_map
    (μ := (μ P)⁻¹ • μ.restrict P) hf.aemeasurable).measure_univ
  rw [Measure.map_smul, eq, hb, Measure.restrict_smul, smul_smul, Measure.smul_apply,
    smul_eq_mul, Measure.restrict_apply_univ] at h
  rw [Measure.map_smul, eq, hb, Measure.restrict_smul, smul_smul,
    ENNReal.eq_inv_of_mul_eq_one_left h, uniformOn]

def shift (c : E) (r : ℝ) (x : E) := r • x + c

lemma shift_cont (c : E) (r : ℝ) : Continuous (shift c r) := by unfold shift; fun_prop

lemma shift_preimage (k : ℕ) (c : E) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    shift c r ⁻¹' polygon k c r θ = polygon k 0 1 θ := by
  ext x
  simp only [mem_preimage, polygon, mem_ofPred_eq, shift, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, add_sub_cancel_right, PiLp.zero_apply, sub_zero]
  apply forall_congr'
  intro i
  rw [mul_assoc, mul_assoc, ← mul_add]
  simpa only [mul_one] using
    (mul_le_mul_iff_right₀ hr (b := x 0 * Real.cos (angle k θ i) + x 1 * Real.sin (angle k θ i))
      (c := (1:ℝ)))

lemma shift_volume (c : E) {r : ℝ} (hr : 0 < r) :
    ∃ b : ENNReal, (volume : Measure E).map (shift c r) = b • volume := by
  have ht := measurePreserving_add_right (volume : Measure E) c
  change ∃ b : ENNReal, (volume : Measure E).map ((fun y => y + c) ∘
    (fun x : E => r • x)) = b • volume
  rw [← Measure.map_map ht.measurable (by fun_prop), Measure.map_addHaar_smul volume hr.ne',
    Measure.map_smul, ht.map_eq]
  exact ⟨_,rfl⟩

lemma shift_law {k : ℕ} (hk : 3 ≤ k) (c : E) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (uniformOn (polygon k 0 1 θ)).map (shift c r) = uniformOn (polygon k c r θ) :=
  map_area volume (polygon_measurable ..) (area_unit hk θ).2.1 (area_unit hk θ).2.2
    _ (shift_cont c r).measurable (shift_preimage k c hr θ) (shift_volume c hr)

lemma all_compact {k : ℕ} (hk : 3 ≤ k) (c : E) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    IsCompact (polygon k c r θ) := by
  have hs : Function.Surjective (shift c r) := by
    intro y
    refine ⟨r⁻¹ • (y - c), ?_⟩
    rw [shift, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]
  have hc := (compact_unit hk θ).image (shift_cont c r)
  rwa [← shift_preimage k c hr θ, Set.image_preimage_eq _ hs] at hc

lemma all_area {k : ℕ} (hk : 3 ≤ k) (c : E) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    AreaOK (polygon k c r θ) := by
  have hu := uniform_prob (area_unit hk θ)
  have hp : IsProbabilityMeasure (uniformOn (polygon k c r θ)) := by
    rw [← shift_law hk c hr θ]
    exact Measure.isProbabilityMeasure_map (shift_cont c r).measurable.aemeasurable
  have h := hp.measure_univ
  rw [uniformOn, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ] at h
  exact ⟨polygon_measurable .., pos_of_ne_zero (fun h0 => by simp [h0] at h),
    (all_compact hk c hr θ).measure_lt_top⟩

lemma shift_joint {k n : ℕ} (hk : 3 ≤ k) (c : E) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (h : Joint (polygon k 0 1 θ) n 0) : Joint (polygon k c r θ) n ((n:ℝ) • c) := by
  obtain ⟨μ,hμ,hm,hz⟩ := h
  let F (x : Fin n → E) (i : Fin n) := shift c r (x i)
  have hF : Measurable F := measurable_pi_lambda _ fun i =>
    (shift_cont c r).measurable.comp (measurable_pi_apply i)
  refine ⟨μ.map F, Measure.isProbabilityMeasure_map hF.aemeasurable, ?_, ?_⟩
  · intro i
    rw [Measure.map_map (measurable_pi_apply i) hF, ← shift_law hk c hr θ,
      ← hm i, Measure.map_map (shift_cont c r).measurable (measurable_pi_apply i)]
    rfl
  · rw [ae_map_iff hF.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
    filter_upwards [hz] with x hx
    change ∑ i, (r • x i + c) = _
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, hx, smul_zero, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

lemma centroid_from_joint {K : Set E} {n : ℕ} (hn : 0 < n) {c : E}
    (hi : Integrable (fun x => x) (uniformOn K)) (h : Joint K n ((n:ℝ) • c)) :
    (∫ x, x ∂uniformOn K) = c := by
  obtain ⟨μ,hμ,hm,hz⟩ := h
  have hj (i : Fin n) : Integrable (fun x => x) (μ.map (fun y => y i)) := by
    rw [hm]; exact hi
  have hk (i : Fin n) : Integrable (fun x => x i) μ :=
    (integrable_map_measure (hj i).aestronglyMeasurable (measurable_pi_apply i).aemeasurable).mp (hj i)
  have he (i : Fin n) : (∫ x, x i ∂μ) = ∫ x, x ∂uniformOn K := by
    rw [← hm i]
    exact (integral_map (μ := μ) (φ := fun x : Fin n → E => x i) (f := fun x => x)
      (measurable_pi_apply i).aemeasurable (hj i).aestronglyMeasurable).symm
  have hs : (∫ x, ∑ i, x i ∂μ) = ∫ _x, (n:ℝ) • c ∂μ := integral_congr_ae hz
  rw [integral_finsetSum _ (fun i _ => hk i), integral_const, probReal_univ, one_smul] at hs
  apply (smul_right_injective E (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0))
  simpa only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_smul_eq_nsmul] using hs

lemma all_from_unit {k n : ℕ} (hk : 3 ≤ k) (hn : 3 ≤ n) (c : E)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) (h : Joint (polygon k 0 1 θ) n 0) :
    AreaOK (polygon k c r θ) ∧
    Integrable (fun x : E => x) (uniformOn (polygon k c r θ)) ∧
    (∫ x : E, x ∂uniformOn (polygon k c r θ)) = c ∧
    Joint (polygon k c r θ) n ((n:ℝ) • c) := by
  have ha := all_area hk c hr θ
  have hh := shift_joint hk c hr θ h
  have hi : Integrable (fun x : E => x) (uniformOn (polygon k c r θ)) :=
    (continuous_id.continuousOn.integrableOn_compact (all_compact hk c hr θ)).integrable.smul_measure
      (ENNReal.inv_ne_top.mpr ha.2.1.ne')
  exact ⟨ha, hi, centroid_from_joint (by omega) hi hh, hh⟩

end RegularMix.Rest
end
