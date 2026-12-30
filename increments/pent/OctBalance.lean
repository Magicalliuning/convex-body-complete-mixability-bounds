import OctSide

/-! The negative side has at least four ninths of the full area. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Eight
open Normalize Chord
open PentMix.Table.Slide (area_by_lines section_compact)
open PentMix.Table.Nine (sec)

variable {P : Set E} {a b : E} {p q L R : ℝ}

def factor (P : Set E) (a b : E) := |(det 0 (a-b) (b-centroid P))⁻¹|

namespace Band
variable (h : Band P a b p q L R)
include h

lemma wpos : 0 < L+R := by linarith [h.bounds.1]

lemma scale_pos : 0 < factor P a b := abs_pos.mpr (inv_ne_zero h.toExcluded.independent)

lemma start : front P a b 0 = L+R := by
  change volume.real (sec P a b 0) = _
  rw [h.zero,Real.volume_real_Icc,max_eq_left (by linarith [h.wpos])]
  ring

lemma reverse_ne : det 0 (a-b) (-(b-centroid P)) ≠ 0 := by
  rw [show det 0 (a-b) (-(b-centroid P)) = -det 0 (a-b) (b-centroid P) by simp [det];ring]
  exact neg_ne_zero.mpr h.toExcluded.independent

lemma front_int : Integrable (front P a b) volume :=
  (area_by_lines h.toExcluded.independent h.hp.1 (centroid P)).1

lemma back_int : Integrable (back P a b) volume := by
  have hi : Integrable (width P (centroid P) (a-b) (-(b-centroid P))) volume :=
    (area_by_lines h.reverse_ne h.hp.1 (centroid P)).1
  rw [width_neg] at hi
  exact hi

lemma side_pos : Side (unitWidth (L+R) (front P a b)) :=
  scaled_width h.hp h.toExcluded.independent h.start h.wpos

lemma side_neg : Side (unitWidth (L+R) (back P a b)) := by
  have h₀ : width P (centroid P) (a-b) (-(b-centroid P)) 0 = L+R := by
    simp only [width_neg,neg_zero]
    exact h.start
  have ht := scaled_width h.hp h.reverse_ne h₀ h.wpos
  rw [width_neg] at ht
  exact ht

lemma opposite : Opposite (unitWidth (L+R) (front P a b)) (unitWidth (L+R) (back P a b)) := by
  intro x y hx hy hp hq
  have hw := inv_pos.mpr h.wpos
  have ha : 0 < front P a b x := pos_of_mul_pos_right hp hw.le
  have hb : 0 < back P a b y := pos_of_mul_pos_right hq hw.le
  have he := through_sections h.hp h.toExcluded.independent (neg_nonpos.mpr hy) hx
      (nonempty_width hb) (nonempty_width ha)
  have hs : width P (centroid P) (a-b) (b-centroid P) 0 = L+R := h.start
  rw [hs] at he
  unfold unitWidth back front
  have hw' := inv_mul_cancel₀ h.wpos.ne'
  linarith only [mul_le_mul_of_nonneg_left he hw.le,congrArg (fun t => (x+y)*t) hw']

lemma moments :
    moment (unitWidth (L+R) (front P a b)) = moment (unitWidth (L+R) (back P a b)) := by
  obtain ⟨hi,he⟩ := width_first h.hp h.toExcluded.independent
  rw [← split_integral hi] at he
  simp only [mass,neg_mul,integral_neg] at he
  have hh : moment (front P a b) = moment (back P a b) := by
    unfold moment back front
    linarith only [he]
  unfold moment unitWidth
  simp only [mul_left_comm _ (L+R)⁻¹,integral_const_mul]
  exact congrArg (fun t => (L+R)⁻¹*t) hh

lemma masses : 4*mass (front P a b) ≤ 5*mass (back P a b) := by
  have ht := mass_ratio h.side_neg h.side_pos h.opposite.symm h.moments.symm
  have ht' := mul_le_mul_of_nonneg_left ht h.wpos.le
  have he (f : ℝ → ℝ) : (L+R)*mass (unitWidth (L+R) f) = mass f :=
    restore h.wpos f _
  linarith only [ht',he (front P a b),he (back P a b)]

lemma area_bound : 4*(factor P a b * volume.real P) ≤ 9*mass (back P a b) := by
  have he : mass (front P a b) + mass (back P a b) = factor P a b * volume.real P :=
    (split_integral h.front_int).trans
      (area_by_lines h.toExcluded.independent h.hp.1 (centroid P)).2
  linarith only [he,h.masses]

lemma baseline : L+R ≤ mass (front P a b) := by
  have hm : (∫ _y in Icc (0:ℝ) 1, L+R) ≤ ∫ y in Icc (0:ℝ) 1, front P a b y := by
    refine setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      h.front_int.integrableOn measurableSet_Icc ?_
    intro y hy
    have he := measureReal_mono (μ:=volume) (h.up hy)
      (section_compact h.toExcluded.independent h.hp.1 (centroid P) y).measure_lt_top.ne
    rw [Real.volume_real_Icc] at he
    have hw := mul_nonneg (show 0 ≤ 1-(L+R) by linarith [h.bounds.2.1]) hy.1
    change L+R ≤ volume.real (sec P a b y)
    apply le_trans _ he
    apply le_trans _ (le_max_left _ _)
    unfold lowX highX
    linarith only [hw]
  rw [setIntegral_const,Real.volume_real_Icc] at hm
  norm_num at hm
  have hnn : 0 ≤ ∫ y in Ici (1:ℝ), front P a b y := integral_nonneg (fun _ => measureReal_nonneg)
  rw [mass,side_split h.front_int.integrableOn zero_le_one]
  linarith only [hm,hnn]

lemma mass_min : 4/5*(L+R) ≤ mass (back P a b) := by
  linarith only [h.baseline,h.masses]

lemma head :
    (L+R)*spanY p q - (L+R)^2*(spanY p q)^2/(4*mass (back P a b)) ≤
      ∫ t in Icc 0 (spanY p q), back P a b t := by
  let f := unitWidth (L+R) (back P a b)
  have he : (L+R)*mass f = mass (back P a b) := restore h.wpos _ _
  have hm : 0 < mass f := h.side_neg.pos
  have hw := h.wpos
  have hb : spanY p q ≤ 2*mass f := by
    have h₁ : 4/5 ≤ mass f := le_of_mul_le_mul_left (by linarith only [he,h.mass_min]) hw
    linarith only [h₁,h.bounds.2.2.2]
  have hb' : 0 ≤ spanY p q := by linarith only [h.bounds.2.2.1]
  have hv := mul_le_mul_of_nonneg_left (head_estimate h.side_neg hb' hb) hw.le
  rw [restore hw] at hv
  refine le_trans (le_of_eq ?_) hv
  rw [← he]
  change _ = (L+R)*(spanY p q - (spanY p q)^2/(4*mass f))
  field_simp

end Band
end PentMix.Table.Eight
