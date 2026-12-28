import JoinLaw
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.ContinuousAffineEquiv

/- Ordinary product Lebesgue area, including the boundary of the body. -/
noncomputable section
open MeasureTheory Set CentralInterval SquareFan
namespace ParaShell

def areaOf (K : Set Plane) : ℝ := volume.real K
def uniformOn (K : Set Plane) : Measure Plane := (volume K)⁻¹ • volume.restrict K

lemma area_square : areaOf Q = 4 := by
  rw [areaOf,measureReal_def,Measure.volume_eq_prod, Q, Measure.prod_prod,
    Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

lemma uniform_square : uniformOn Q = uniformQ := by
  rw [uniformOn, Q, Measure.volume_eq_prod,Measure.prod_prod, Real.volume_Icc,
    uniformQ,uniformI,restrict_Ioc_eq_restrict_Icc,Measure.prod_smul_left,
    Measure.prod_smul_right,smul_smul,Measure.prod_restrict]
  rw [show (1:ℝ) - -1 = 2*1 by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
  rw [ENNReal.mul_inv (by right; exact ENNReal.ofReal_ne_top)
    (by left; exact ENNReal.ofReal_ne_top)]

lemma unit_haar : (volume : Measure Plane).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

lemma square_center : center uniformQ = 0 := by
  have hi : Integrable (fun x : Plane => x) uniformQ := box_int (r := 1) square_mem continuous_id'
  apply Prod.ext
  · rw [center,fst_integral hi,U_square (F := fun x : Plane => x.1) continuous_fst]
    change U (fun x => U (fun _ => x)) = 0
    simp_rw [U_const]
    exact U_id
  · rw [center,snd_integral hi,U_square (F := fun x : Plane => x.2) continuous_snd]
    change U (fun _ => U (fun y => y)) = 0
    rw [U_id,U_const]

variable {K : Set Plane}

lemma area_pos_of_square (hc : IsCompact K) (h : Q ⊆ K) : 0 < areaOf K :=
  lt_of_lt_of_le (by rw [area_square]; norm_num : 0 < areaOf Q)
    (measureReal_mono h hc.measure_lt_top.ne)

lemma uniform_prob_of_pos (h : 0 < areaOf K) : IsProbabilityMeasure (uniformOn K) := by
  have hd := ENNReal.toReal_pos_iff.mp h
  constructor
  rw [uniformOn,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hd.1.ne' hd.2.ne

lemma uniform_mem (hm : MeasurableSet K) : ∀ᵐ x ∂uniformOn K, x ∈ K := by
  unfold uniformOn
  exact Measure.ae_smul_measure (ae_restrict_mem hm) _

lemma uniform_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Plane → E) :
    (∫ x, f x ∂uniformOn K) = (areaOf K)⁻¹ • (∫ x in K, f x) := by
  rw [uniformOn,integral_smul_measure, ENNReal.toReal_inv, areaOf, measureReal_def]

end ParaShell
