import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Segment averages, including segments of length zero. -/
noncomputable section
open MeasureTheory Set
namespace RegularMix.P5

def seg (p q t : ℝ) : ℝ := (q - p) * t + p

def av (f : ℝ → ℝ) (p q : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, f (seg p q t)

def prim (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, f t

lemma prim_zero (f : ℝ → ℝ) : prim f 0 = 0 := by simp [prim]

lemma prim_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (prim f) :=
  (intervalIntegral.differentiable_integral_of_continuous hf).continuous

lemma prim_deriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (prim f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

lemma prim_sub {f : ℝ → ℝ} (hf : Continuous f) (p q : ℝ) :
    prim f q - prim f p = ∫ x in p..q, f x :=
  intervalIntegral.integral_interval_sub_left
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

lemma av_length (f : ℝ → ℝ) (p q : ℝ) :
    (q - p) * av f p q = ∫ x in p..q, f x := by
  unfold av seg
  rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_add]
  simp

lemma av_prim {f : ℝ → ℝ} (hf : Continuous f) (p q : ℝ) :
    (q - p) * av f p q = prim f q - prim f p := by rw [av_length, prim_sub hf]

lemma av_diag (f : ℝ → ℝ) (p : ℝ) : av f p p = f p := by
  simp [av, seg]

lemma av_flip (f : ℝ → ℝ) (p q : ℝ) : av f q p = av f p q := by
  by_cases h : p = q
  · rw [h]
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  rw [av_length, intervalIntegral.integral_symm, ← av_length]
  ring

lemma av_cut {f : ℝ → ℝ} (hf : Continuous f) (b c : ℝ) :
    c * av f (-(b+c)) (c-b) + b * av f (c-b) (b+c) =
    (b+c) * av f (-(b+c)) (b+c) := by
  linear_combination (av_prim hf (-(b+c)) (c-b)) / 2 +
    (av_prim hf (c-b) (b+c)) / 2 - (av_prim hf (-(b+c)) (b+c)) / 2

lemma seg_in {p q a b t : ℝ} (hp : p ∈ Icc a b) (hq : q ∈ Icc a b)
    (ht : t ∈ Icc (0 : ℝ) 1) : seg p q t ∈ Icc a b := by
  unfold seg
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr ht.2),
      mul_nonneg (sub_nonneg.mpr hq.1) ht.1]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr ht.2),
      mul_nonneg (sub_nonneg.mpr hq.2) ht.1]

lemma int3 {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t + g t + h t) :
    0 ≤ (∫ t in (0 : ℝ)..1, f t) + (∫ t in (0 : ℝ)..1, g t) + ∫ t in (0 : ℝ)..1, h t := by
  have hfg : Continuous (fun t => f t + g t) := hf.add hg
  rw [← intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    ← intervalIntegral.integral_add (hfg.intervalIntegrable _ _) (hh.intervalIntegrable _ _)]
  exact intervalIntegral.integral_nonneg zero_le_one hp

lemma av3 {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) {p p' q q' r r' : ℝ}
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f (seg p p' t) + g (seg q q' t) + h (seg r r' t)) :
    0 ≤ av f p p' + av g q q' + av h r r' := by
  exact int3 (hf.comp (by unfold seg; fun_prop : Continuous (seg p p')))
    (hg.comp (by unfold seg; fun_prop : Continuous (seg q q')))
    (hh.comp (by unfold seg; fun_prop : Continuous (seg r r'))) hp

end RegularMix.P5
