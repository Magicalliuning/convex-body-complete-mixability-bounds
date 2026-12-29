import BoxAreas

/- First moment bookkeeping for an arbitrary inscribed triangle and
its complement, including the case of a null remainder. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.LocalAreas
open Pair
variable {P U : Set E} {a b c z : E}

lemma subset_triangle (hp : Convex ℝ P) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) :
    cell a b c ⊆ P := by
  rintro _ ⟨x,hx,rfl⟩
  exact pt_mem hp ha hb hc hx

lemma area_body (hp : IsPentagon P) : 0 < volume.real P :=
  ENNReal.toReal_pos (area_pos hp).ne' hp.1.measure_lt_top.ne

lemma inside_mass (hp : IsPentagon P) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) :
    volume.real (cell a b c) ≤ volume.real P :=
  measureReal_mono (subset_triangle hp.2.1 ha hb hc) hp.1.measure_lt_top.ne

lemma small_mean (hp : IsPentagon P) (hs : U ⊆ P) (hm : MeasurableSet U) :
    ∃ z ∈ P, ∀ j : Fin 2, (∫ x in U, coord j x) = volume.real U * z j := by
  by_cases hv : volume U = 0
  · refine ⟨_,Pair.centroid_mem hp,fun i => ?_⟩
    rw [measureReal_def,hv,ENNReal.toReal_zero,zero_mul,Measure.restrict_eq_zero.mpr hv,
      integral_zero_measure]
  have hf := finite_part hp hs
  have hprob : IsProbabilityMeasure (uniformOn U) := by
    constructor
    rw [uniformOn,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hv hf
  have hi : Integrable (fun p : E => p) (uniformOn U) :=
    ((continuous_id.continuousOn.integrableOn_compact (μ:=volume) hp.1).mono_set hs).smul_measure
      (ENNReal.inv_ne_top.mpr hv)
  have hae : ∀ᵐ p ∂uniformOn U, p ∈ P := Measure.ae_smul_measure
    ((ae_restrict_mem (μ:=volume) hm).mono (fun _ h => hs h)) _
  refine ⟨centroid U,hp.2.1.integral_mem hp.1.isClosed hae hi,fun i => ?_⟩
  have he : centroid U i = ∫ p, coord i p ∂uniformOn U :=
    ((EuclideanSpace.proj i).integral_comp_comm hi).symm
  have hv' := ENNReal.toReal_pos hv hf
  rw [he,uniformOn,integral_smul_measure,smul_eq_mul,measureReal_def,ENNReal.toReal_inv,
    mul_inv_cancel_left₀ hv'.ne']

lemma cell_integral_pos (h : 0 < det a b c) (i : Fin 2) :
    3 * (∫ p in cell a b c, coord i p) = volume.real (cell a b c)*(a i+b i+c i) := by
  rw [integral_cell,weighted_cell,abs_of_pos h]
  have ht := tri_coordinate i h
  rw [S_area] at ht
  linarith only [congrArg (fun x => det a b c*x) ht]

lemma cell_integral (h : det a b c ≠ 0) (i : Fin 2) :
    3 * (∫ p in cell a b c, coord i p) = volume.real (cell a b c)*(a i+b i+c i) := by
  rcases lt_or_gt_of_ne h with h'|h'
  · have hp : 0 < det a c b := by rw [det_last_swap];linarith only [h']
    have he : cell a b c = cell a c b := by
      ext p
      rw [mem_cell h,mem_cell hp.ne',det_last_swap a b c,det_swap b c p,det_swap a c p,
        det_swap b a p]
      simp only [neg_div,div_neg,neg_neg]
      tauto
    rw [he,cell_integral_pos hp,add_right_comm (a i) (c i) (b i)]
  exact cell_integral_pos h' i

def Moment (P : Set E) (a b c z : E) :=
  ∀ i : Fin 2, 3 * volume.real P * centroid P i =
    volume.real (cell a b c) * (a i+b i+c i) +
      3 * (volume.real P - volume.real (cell a b c)) * z i

lemma outside_mean (hp : IsPentagon P) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hd : det a b c ≠ 0) : ∃ z ∈ P, Moment P a b c z := by
  have hm := (cell_compact a b c).measurableSet
  have hs := subset_triangle hp.2.1 ha hb hc
  obtain ⟨z,hz,he⟩ := small_mean hp (sdiff_subset (s:=P) (t:=cell a b c))
    (hp.1.measurableSet.diff hm)
  refine ⟨z,hz,fun i => ?_⟩
  have hi := he i
  rw [setIntegral_sdiff hm ((map_continuous (coord i)).continuousOn.integrableOn_compact hp.1) hs,
    measureReal_sdiff hs hm hp.1.measure_lt_top.ne] at hi
  linarith only [hi,mean_coord hp i,cell_integral hd i]

end PentMix.Table.LocalAreas
