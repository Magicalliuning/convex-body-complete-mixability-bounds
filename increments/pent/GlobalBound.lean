import GlobalFloor
import Coordinates

/-! Bound all centered vertices of any negative polygon for a fixed test. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Vary
open Normalize
variable {P : Set E} {F : C(E, ℝ)} {M : ℝ} {z : E}

def contraction (z x : E) := (1/2:ℝ) • x + (1/2:ℝ) • z

lemma contraction_cont (z : E) : Continuous (contraction z) := by unfold contraction;fun_prop

lemma contraction_area (z : E) (P : Set E) :
    volume (contraction z '' P) = ENNReal.ofReal ((1/2:ℝ)^2) * volume P := by
  have h : contraction z = frame ((1/2:ℝ) • z) (xy (1/2) 0) (xy 0 (1/2)) := by
    funext p
    ext j
    fin_cases j <;> simp [contraction,frame,xy,mul_comm,add_comm]
  rw [h,frame_image_volume]
  norm_num [det,xy]

lemma contraction_integral {f : E → ℝ} (hf : Continuous f) (z : E) (P : Set E) :
    (∫ x in contraction z '' P, f x) = (1/2:ℝ)^2 * ∫ x in P, f (contraction z x) := by
  have he : volume.restrict (contraction z '' P) =
      ENNReal.ofReal ((1/2:ℝ)^2) • ((volume.restrict P).map (contraction z)) := by
    ext U hU
    rw [Measure.restrict_apply hU,← image_preimage_inter,contraction_area,Measure.smul_apply,
      smul_eq_mul,Measure.map_apply (contraction_cont z).measurable hU,
      Measure.restrict_apply ((contraction_cont z).measurable hU)]
  rw [he,integral_smul_measure,integral_map (contraction_cont z).measurable.aemeasurable
    hf.aestronglyMeasurable,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

lemma avg_norm (hp : IsPentagon P) (hz : z ∈ P) (g : E) :
    volume.real P * ‖z-g‖ ≤ 9 * ∫ x in P, ‖x-g‖ := by
  let f : E → ℝ := fun x => ‖x-g‖
  have hf : Continuous f := by unfold f;fun_prop
  have hi : IntegrableOn f P volume := hf.continuousOn.integrableOn_compact hp.1
  have hs : contraction z '' P ⊆ P := by
    rintro _ ⟨x,hx,rfl⟩
    exact hp.2.1 hx hz (by norm_num) (by norm_num) (by norm_num)
  have hsub : (∫ x in contraction z '' P, f x) ≤ ∫ x in P, f x := setIntegral_mono_set hi
    (Filter.Eventually.of_forall (show ∀ x, 0 ≤ f x from fun x => norm_nonneg _))
    (Filter.Eventually.of_forall (fun _ hx => hs hx))
  rw [contraction_integral hf] at hsub
  have hpoint (x : E) : ‖z-g‖ ≤ 2*f (contraction z x) + f x := by
    have e : z-g = (2:ℝ) • (contraction z x-g) - (x-g) := by
      ext i
      simp only [contraction,PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul]
      ring
    rw [e]
    apply le_trans (norm_sub_le _ _)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hi' : IntegrableOn (fun x => 2*f (contraction z x)) P volume :=
    (continuous_const.mul (hf.comp (contraction_cont z))).continuousOn.integrableOn_compact hp.1
  have h : (∫ _ in P, ‖z-g‖) ≤ ∫ x in P, 2*f (contraction z x) + f x :=
    setIntegral_mono_on (integrableOn_const hp.1.measure_lt_top.ne) (hi'.add hi)
      hp.1.measurableSet (fun x _ => hpoint x)
  rw [setIntegral_const,smul_eq_mul,integral_add hi' hi,integral_const_mul] at h
  change volume.real P * ‖z-g‖ ≤ 9 * ∫ x in P, f x
  linarith only [h,hsub]

lemma sign_iff (hp : IsPentagon P) :
    value P F < 0 ↔ (∫ x in P, F (x-centroid P)) < 0 := by
  have hv : 0 < volume.real P := ENNReal.toReal_pos (area_pos hp).ne' hp.1.measure_lt_top.ne
  rw [value,uniformOn,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,← Measure.real_def]
  constructor
  · exact fun h => neg_of_mul_neg_right h (inv_pos.mpr hv).le
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hv)

theorem radius (hp : IsPentagon P) (hg : ∀ y, ‖y‖-M ≤ F y)
    (hn : value P F < 0) (hz : z ∈ P) : ‖z-centroid P‖ < 9*M := by
  have hi : IntegrableOn (fun x => ‖x-centroid P‖) P volume :=
    (show Continuous (fun x => ‖x-centroid P‖) by fun_prop).continuousOn.integrableOn_compact hp.1
  have hk : IntegrableOn (fun x => F (x-centroid P)) P volume :=
    (recenter F (centroid P)).continuous.continuousOn.integrableOn_compact hp.1
  have hM : IntegrableOn (fun _ => M) P volume := integrableOn_const hp.1.measure_lt_top.ne
  have hle : (∫ x in P, ‖x-centroid P‖-M) ≤ ∫ x in P, F (x-centroid P) :=
    setIntegral_mono_on (hi.sub hM) hk hp.1.measurableSet (fun x _ => hg _)
  rw [integral_sub hi hM,setIntegral_const,smul_eq_mul] at hle
  apply lt_of_mul_lt_mul_left _ (measureReal_nonneg (μ:=volume) (s:=P))
  linarith only [avg_norm hp hz (centroid P),hle,(sign_iff hp).mp hn]

end PentMix.Table.Vary
