import SquareUniform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open MeasureTheory Set CentralInterval SquareFan
namespace ParaShell

abbrev J := Icc (-1 : ℝ) 1

def U (f : ℝ → ℝ) := ∫ x, f x ∂uniformI 1

theorem unit_prob : IsProbabilityMeasure (uniformI 1) := uniform_prob (by norm_num)

lemma U_mass (f : ℝ → ℝ) : U f = (∫ x in (-1:ℝ)..1, f x) / 2 := by
  rw [U, uniform_expect (by norm_num), mass, mul_one]

variable {f g : ℝ → ℝ}

lemma U_const (b : ℝ) : U (fun _ => b) = b := by
  rw [U_mass, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma U_mul (b : ℝ) (f : ℝ → ℝ) : U (fun x => b * f x) = b * U f :=
  integral_const_mul b f

lemma U_add (hf : Continuous f) (hg : Continuous g) :
    U (fun x => f x + g x) = U f + U g := by
  rw [U_mass, U_mass, U_mass, intervalIntegral.integral_add (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _), add_div]

lemma U_sub (hf : Continuous f) (hg : Continuous g) :
    U (fun x => f x - g x) = U f - U g := by
  rw [U_mass, U_mass, U_mass, intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _), sub_div]

lemma U_neg (f : ℝ → ℝ) : U (fun x => -f x) = -U f := integral_neg f

lemma U_flip (f : ℝ → ℝ) : U (fun x => f (-x)) = U f := by
  rw [U_mass,intervalIntegral.integral_comp_neg,neg_neg,U_mass]

lemma U_mono (hf : Continuous f) (hg : Continuous g) (h : ∀ x ∈ J, f x ≤ g x) :
    U f ≤ U g := by
  rw [U_mass,U_mass]
  exact div_le_div_of_nonneg_right (intervalIntegral.integral_mono_on (by norm_num)
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h) (by norm_num)

lemma U_nonneg (h : ∀ x ∈ J, 0 ≤ f x) : 0 ≤ U f := by
  rw [U_mass]
  exact div_nonneg (intervalIntegral.integral_nonneg (by norm_num) h) (by norm_num)

lemma U_id : U (fun x => x) = 0 := by
  rw [U_mass,integral_id]
  norm_num

lemma U_sq : U (fun x => x^2) = 1/3 := by
  rw [U_mass,integral_pow]
  norm_num

lemma U_abs : U (fun x => |x|) = 1/2 := by
  rw [U_mass,← intervalIntegral.integral_add_adjacent_intervals
    (continuous_id'.abs.intervalIntegrable _ (0:ℝ)) (continuous_id'.abs.intervalIntegrable _ _)]
  have e : (∫ x : ℝ in (0:ℝ)..1, |x|) = 1/2 := by
    have ht : (∫ x : ℝ in (0:ℝ)..1, |x|) = ∫ x in (0:ℝ)..1, x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
      exact abs_of_nonneg hx.1
    rw [ht,integral_id]
    norm_num
  have en := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1) (fun x => |x|)
  simp only [abs_neg,neg_zero] at en
  rw [← en,e]
  norm_num

lemma U_triple (hf : Continuous f) (h : Triple 1 f) : 0 ≤ U f := by
  rw [U_mass]
  exact div_nonneg (mass_bounds hf h 0 le_rfl (by norm_num)).1 (by norm_num)

lemma U_cont {X : Type} [MetricSpace X] [ProperSpace X] (F : X → ℝ → ℝ)
    (h : Continuous (fun z : X × ℝ => F z.1 z.2)) : Continuous (fun x => U (F x)) := by
  simp_rw [U,line_expect]
  apply continuous_segment _ _ _ continuous_const
  exact h.comp (show Continuous (fun z : X × ℝ => (z.1,2*z.2-1)) by fun_prop)

lemma unit_mem : ∀ᵐ x ∂uniformI 1, x ∈ J := by
  unfold uniformI
  apply Measure.ae_smul_measure
  exact (ae_restrict_mem measurableSet_Ioc).mono (fun _ hx => Ioc_subset_Icc_self hx)

lemma square_mem : ∀ᵐ x ∂uniformQ, x ∈ Q := by
  have := unit_prob
  exact (Measure.quasiMeasurePreserving_fst.ae unit_mem).and
    (Measure.quasiMeasurePreserving_snd.ae unit_mem)

lemma square_int {F : Plane → ℝ} (h : Continuous F) : Integrable F uniformQ := by
  have ei := h.continuousOn.integrableOn_compact (show IsCompact Q from
    isCompact_Icc.prod isCompact_Icc) (μ := uniformQ)
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem square_mem] at ei

lemma U_swap (F : ℝ → ℝ → ℝ) (h : Continuous (fun z : Plane => F z.1 z.2)) :
    U (fun x => U (fun y => F x y)) = U (fun y => U (fun x => F x y)) := by
  have := unit_prob
  exact integral_integral_swap (f := F) (square_int h)

lemma U_square {F : Plane → ℝ} (hf : Continuous F) :
    (∫ x, F x ∂uniformQ) = U (fun x => U (fun y => F (x,y))) := by
  have := unit_prob
  exact integral_prod F (square_int hf)

lemma square_avg {F : Plane → ℝ} (hf : Continuous F) :
    avg F = U (fun x => U (fun y => F (x,y))) := by
  rw [← uniform_avg hf (square_int hf), U_square hf]

lemma U_family {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hp : ∀ x ∈ J, ∀ y ∈ J, ∀ z ∈ J, x+y+z=0 → 0 ≤ f x + g y + h z) :
    0 ≤ U f + U g + U h := by
  rw [← U_add hf hg,← U_add (f := fun x => f x + g x) (hf.add hg) hh]
  apply U_triple ((hf.add hg).add hh)
  intro x hx y hy z hz he
  simp only [Pi.add_apply]
  linarith only [hp x hx y hy z hz he, hp y hy z hz x hx (by linarith only [he]),
    hp z hz x hx y hy (by linarith only [he])]

end ParaShell
