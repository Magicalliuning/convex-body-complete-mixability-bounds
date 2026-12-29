import ShortBand

/- Fubini in an affine frame. The determinant normalization is kept
explicit to allow any prescribed nonzero direction for the chord. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Chord
open Normalize Slide
variable {P : Set E} {o r s : E} {F : E → ℝ}

def cost (P : Set E) (o r s : E) (F : E → ℝ) (y : ℝ) :=
  ∫ x in sectionAt o r s P y, F (frame o r s (xy x y))

def width (P : Set E) (o r s : E) (y : ℝ) := volume.real (sectionAt o r s P y)

lemma chart_map (h : det 0 r s ≠ 0) (o : E) :
    (volume.prod volume).map (chart o r s) = ENNReal.ofReal |(det 0 r s)⁻¹| • volume := by
  have hd : (lin 0 r s).det ≠ 0 := by rw [det_lin];exact h
  have hm : Measurable (chart o r s) := (frame_cont o r s).measurable.comp unimodular.measurable
  ext U hU
  have he := unimodular.measure_preimage
    (hU.preimage (frame_cont o r s).measurable).nullMeasurableSet
  rw [Measure.map_apply hm hU,Measure.smul_apply,smul_eq_mul]
  change volume ((fun p : ℝ × ℝ => xy p.1 p.2) ⁻¹' (frame o r s ⁻¹' U)) = _
  rw [he,frame_lin,preimage_comp,Measure.addHaar_preimage_linearMap volume hd,
    measure_preimage_add_right,det_lin]

lemma fubini (h : det 0 r s ≠ 0) (o : E) (hp : IsCompact P) (hf : Continuous F) :
    Integrable (cost P o r s F) volume ∧
    (∫ y, cost P o r s F y) = |(det 0 r s)⁻¹| * (∫ p in P, F p) := by
  have hm : Measurable (chart o r s) := (frame_cont o r s).measurable.comp unimodular.measurable
  have hf' : Measurable (P.indicator F) := hf.measurable.indicator hp.measurableSet
  have hi : Integrable (P.indicator F ∘ chart o r s) (volume.prod volume) := by
    rw [← integrable_map_measure hf'.aestronglyMeasurable hm.aemeasurable,chart_map h]
    exact ((hf.continuousOn.integrableOn_compact hp).integrable_indicator hp.measurableSet).smul_measure
      ENNReal.ofReal_ne_top
  have he : cost P o r s F =
      fun y => ∫ x, (P.indicator F ∘ chart o r s) (x,y) := by
    funext y
    have hk : MeasurableSet (sectionAt o r s P y) :=
      (section_compact h hp o y).measurableSet
    rw [cost,← integral_indicator hk]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : frame o r s (xy x y) ∈ P <;> simp [indicator,chart,sectionAt,hx]
  rw [he]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_prod_symm _ hi]
  change (∫ p, P.indicator F (chart o r s p) ∂(volume.prod volume)) = _
  rw [← integral_map hm.aemeasurable hf'.aestronglyMeasurable,chart_map h,
    integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul,
    integral_indicator hp.measurableSet]

def transverse (o r s p : E) : ℝ :=
  (1/det 0 r s) * (r 0 * (p 1-o 1) - r 1 * (p 0-o 0))

lemma transverse_chart (h : det 0 r s ≠ 0) (o : E) (x y : ℝ) :
    transverse o r s (frame o r s (xy x y)) = y := by
  have he : r 0 * ((frame o r s (xy x y)) 1-o 1) -
      r 1 * ((frame o r s (xy x y)) 0-o 0) = (det 0 r s)*y := by
    rw [frame_xy]
    simp only [det,PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul]
    ring
  rw [transverse,he,one_div,inv_mul_cancel_left₀ h]

lemma transverse_int (hp : IsPentagon P) (r s : E) :
    (∫ p in P, transverse (centroid P) r s p) = 0 := by
  let g := centroid P
  have hi (j : Fin 2) : IntegrableOn (fun p : E => p j-g j) P volume :=
    (Continuous.continuousOn (by fun_prop : Continuous (fun p : E => p j-g j))).integrableOn_compact hp.1
  have hz (j : Fin 2) : (∫ p in P, p j-g j) = 0 := by
    change (∫ p in P, coord j p-g j) = 0
    rw [integral_sub ((map_continuous (coord j)).continuousOn.integrableOn_compact hp.1)
      (integrableOn_const hp.1.measure_lt_top.ne),setIntegral_const,smul_eq_mul,← mean_coord hp]
    exact sub_self _
  unfold transverse
  rw [integral_const_mul,integral_sub ((hi 1).const_mul _) ((hi 0).const_mul _),
    integral_const_mul,integral_const_mul,hz 1,hz 0]
  ring

lemma width_first (hp : IsPentagon P) (h : det 0 r s ≠ 0) :
    Integrable (fun y => y * width P (centroid P) r s y) volume ∧
    (∫ y, y * width P (centroid P) r s y) = 0 := by
  let g := centroid P
  have he : cost P g r s (transverse g r s) = fun y => y * width P g r s y := by
    funext y
    simp only [cost,transverse_chart h,setIntegral_const,smul_eq_mul,width,mul_comm]
  have hk := fubini h g hp.1 (show Continuous (transverse g r s) by unfold transverse;fun_prop)
  rw [he,show g=centroid P from rfl,transverse_int hp,mul_zero] at hk
  exact hk

lemma split_integral {f : ℝ → ℝ} (h : Integrable f volume) :
    mass f + mass (fun y => f (-y)) = ∫ y, f y := by
  have he := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding f (Iic 0)
  have hm : (fun x : ℝ => -x) ⁻¹' (Iic 0) = Ici 0 := by ext x;simp
  rw [hm] at he
  have hk := integral_add_compl (measurableSet_Ioi (a:=(0:ℝ))) h
  rw [compl_Ioi,← integral_Ici_eq_integral_Ioi] at hk
  unfold mass
  rw [he,hk]

end PentMix.Table.Chord
