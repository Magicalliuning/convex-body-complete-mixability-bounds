import Golden
import Averages
import Mathlib.MeasureTheory.Integral.Prod

/-! Slicing actual product Lebesgue measure, including the axial endpoints. -/
noncomputable section
open MeasureTheory Set
namespace RegularMix.P5

def region : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (0:ℝ) 1 ∧ p.2 ∈ Icc (-(width p.1)) (width p.1)}

lemma region_closed : IsClosed region := by
  have hc : Continuous (fun p : ℝ × ℝ => width p.1) := width_cont.comp continuous_fst
  exact (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le hc.neg continuous_snd).inter (isClosed_le continuous_snd hc))

lemma region_compact : IsCompact region := by
  apply (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)).of_isClosed_subset region_closed
  intro p hp
  exact ⟨hp.1, (neg_le_neg (width_le p.1)).trans hp.2.1, hp.2.2.trans (width_le p.1)⟩

lemma region_pos : 0 < volume region := by
  let U : Set (ℝ × ℝ) :=
    {p | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 ∈ Ioo (-(width p.1)) (width p.1)}
  have hc : Continuous (fun p : ℝ × ℝ => width p.1) := width_cont.comp continuous_fst
  have hu : IsOpen U := (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt hc.neg continuous_snd).inter (isOpen_lt continuous_snd hc))
  have hw : 0 < width t := t_pos.trans_le (width_lower t_pos.le t_lt_c.le)
  have hn : U.Nonempty := ⟨(t,0), ⟨t_pos,t_lt⟩, neg_neg_of_pos hw, hw⟩
  have hs : U ⊆ region := fun _ hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  exact (hu.measure_pos volume hn).trans_le (measure_mono hs)

def vertical (F : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  av (fun y => F (x,y)) (-(width x)) (width x)

lemma vertical_cont {F : ℝ × ℝ → ℝ} (hF : Continuous F) : Continuous (vertical F) := by
  unfold vertical av seg
  have := width_cont
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

private lemma vertical_formula {F : ℝ × ℝ → ℝ} (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (∫ y in Icc (-(width x)) (width x), F (x,y)) = 2*(width x*vertical F x) := by
  have h := width_nonneg hx
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show -(width x) ≤ width x by linarith),
    ← av_length (fun y => F (x,y))]
  unfold vertical
  ring

lemma region_integral {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    (∫ p in region, F p) = 2 * ∫ x in (0:ℝ)..1, width x * vertical F x := by
  have hs := region_closed.measurableSet
  have hi : Integrable (region.indicator F) (volume.prod volume) :=
    (integrable_indicator_iff hs).mpr (hF.continuousOn.integrableOn_compact region_compact)
  rw [← integral_indicator hs, Measure.volume_eq_prod, integral_prod _ hi,
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · rw [Set.indicator_of_mem hx, ← vertical_formula x hx,
      ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    simp only [region, Set.indicator, Set.mem_ofPred_eq, hx, true_and]
  · rw [Set.indicator_of_notMem hx]
    simp only [region, Set.indicator, Set.mem_ofPred_eq, hx, false_and, if_false,
      integral_zero]

end RegularMix.P5
