import Normals
import Region
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Measure

/-! Exact equality of regions and transport of normalized Lebesgue area.
The Haar argument adapts the local project finance_mixability/Ellipsoid.lean,
using a coordinate plane and the Euclidean plane as distinct spaces. -/
noncomputable section
open MeasureTheory Set
namespace RegularMix.P5

lemma place_mem (θ : ℝ) (p : ℝ × ℝ) :
    place θ p ∈ polygon 5 0 1 θ ↔ p ∈ region := by
  rw [polygon_side]
  constructor
  · intro h
    have h₀ := (side0 _ _).mp (h 0)
    have h₁ := (side1 _ _).mp (h 1)
    have h₂ := (side2 _ _).mp (h 2)
    have h₃ := (side3 _ _).mp (h 3)
    have h₄ := (side4 _ _).mp (h 4)
    have hx : p.1 ≤ 1 := by
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_right _ (by linarith [t_pos] : 0 < 2+t)
      linarith only [h₂,h₃]
    exact ⟨⟨h₀,hx⟩, neg_le.mp (le_min h₁ h₂), le_min h₄ h₃⟩
  · intro hp j
    have hneg : -p.2 ≤ width p.1 := neg_le.mp hp.2.1
    have hpos : p.2 ≤ width p.1 := hp.2.2
    fin_cases j
    · exact (side0 _ _).mpr hp.1.1
    · exact (side1 _ _).mpr (le_min_iff.mp hneg).1
    · exact (side2 _ _).mpr (le_min_iff.mp hneg).2
    · exact (side3 _ _).mpr (le_min_iff.mp hpos).2
    · exact (side4 _ _).mpr (le_min_iff.mp hpos).1

lemma place_image (θ : ℝ) : place θ '' region = polygon 5 0 1 θ := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (place_mem θ p).mpr hp
  · intro hx
    let p := (frame θ).symm (x-frame θ (-m,0))
    have he : place θ p = x := by simp [p, place]
    exact ⟨p, (place_mem θ p).mp (he.symm ▸ hx), he⟩

lemma pentagon_compact (θ : ℝ) : IsCompact (polygon 5 0 1 θ) := by
  rw [← place_image]
  exact region_compact.image (place_cont θ)

private lemma place_volume (θ : ℝ) :
    ∃ k : ENNReal, (volume : Measure (ℝ × ℝ)).map (place θ) = k • volume := by
  let e := frame θ
  let b := frame θ (-m,0)
  have hp : Filter.Tendsto e (Filter.cocompact (ℝ × ℝ)) (Filter.cocompact E) := by
    intro s hs
    obtain ⟨C,hC,hsub⟩ := Filter.mem_cocompact.mp hs
    refine Filter.mem_cocompact.mpr ⟨e.symm '' C, hC.image e.symm.continuous, ?_⟩
    intro x hx
    apply hsub
    intro he
    exact hx ⟨e x, he, e.symm_apply_apply x⟩
  let _ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let _ : ((volume : Measure (ℝ × ℝ)).map e).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map volume e.toLinearEquiv.toAddEquiv.toAddMonoidHom
      e.continuous e.surjective hp
  let k : ENNReal := ↑(((volume : Measure (ℝ × ℝ)).map e).addHaarScalarFactor volume)
  have hl : (volume : Measure (ℝ × ℝ)).map e = k • volume :=
    Measure.isAddLeftInvariant_eq_smul ((volume : Measure (ℝ × ℝ)).map e) volume
  have ht := measurePreserving_add_right (volume : Measure E) b
  refine ⟨k, ?_⟩
  change Measure.map ((fun y : E => y+b) ∘ e) volume = _
  rw [← Measure.map_map ht.measurable e.continuous.measurable, hl, Measure.map_smul, ht.map_eq]

def regionLaw : Measure (ℝ × ℝ) := (volume region)⁻¹ • volume.restrict region

lemma region_prob : IsProbabilityMeasure regionLaw := by
  constructor
  rw [regionLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel region_pos.ne' region_compact.measure_ne_top]

lemma place_law (θ : ℝ) : regionLaw.map (place θ) = uniformOn (polygon 5 0 1 θ) := by
  have hf := (place_cont θ).measurable
  obtain ⟨k,hk⟩ := place_volume θ
  have hm : (volume.restrict region).map (place θ) =
      ((volume : Measure (ℝ × ℝ)).map (place θ)).restrict (polygon 5 0 1 θ) := by
    rw [Measure.restrict_map hf (polygon_measurable _ _ _ _)]
    have hi : place θ ⁻¹' polygon 5 0 1 θ = region := Set.ext (place_mem θ)
    rw [hi]
  have hp : ∃ s : ENNReal, regionLaw.map (place θ) = s • volume.restrict (polygon 5 0 1 θ) := by
    rw [regionLaw, Measure.map_smul, hm, hk, Measure.restrict_smul, smul_smul]
    exact ⟨_,rfl⟩
  obtain ⟨s,hs⟩ := hp
  let _ := region_prob
  have hp' : IsProbabilityMeasure (regionLaw.map (place θ)) :=
    Measure.isProbabilityMeasure_map hf.aemeasurable
  have h1 := hp'.measure_univ
  rw [hs, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ] at h1
  rw [hs, ENNReal.eq_inv_of_mul_eq_one_left h1]
  rfl

lemma pentagon_prob (θ : ℝ) : IsProbabilityMeasure (uniformOn (polygon 5 0 1 θ)) := by
  let _ := region_prob
  rw [← place_law]
  exact Measure.isProbabilityMeasure_map (place_cont θ).measurable.aemeasurable

end RegularMix.P5

namespace RegularMix

theorem pentagon_area (θ : ℝ) : AreaOK (polygon 5 0 1 θ) := by
  refine ⟨polygon_measurable _ _ _ _, ?_, (P5.pentagon_compact θ).measure_lt_top⟩
  have hm := (P5.pentagon_prob θ).measure_univ
  rw [uniformOn, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ] at hm
  exact pos_of_ne_zero (fun h => by simp [h] at hm)

end RegularMix
