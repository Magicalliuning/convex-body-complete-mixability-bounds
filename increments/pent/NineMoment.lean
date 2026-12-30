import NineTail

/-! The centroid moment excludes the three missed reflection positions. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Nine
open Chord
namespace Miss

variable {P : Set E} {a b : E} {p q : ℝ} (h : Miss P a b p q)
include h

lemma balanced :
    IntegrableOn (fun t => t*profile P a b t) (Ici 0) volume ∧
    IntegrableOn (fun t => t*profile P a b (-t)) (Ici 0) volume ∧
    moment (profile P a b) = moment (fun t => profile P a b (-t)) := by
  obtain ⟨hi,he⟩ := width_first h.hp h.independent
  have hn : det 0 (a-b) (-(b-centroid P)) ≠ 0 := by
    rw [show det 0 (a-b) (-(b-centroid P)) = -det 0 (a-b) (b-centroid P) by simp [det];ring]
    exact neg_ne_zero.mpr h.independent
  have hj := (width_first h.hp hn).1
  rw [width_neg] at hj
  refine ⟨hi.integrableOn,hj.integrableOn,?_⟩
  rw [← split_integral hi] at he
  simp only [mass,neg_mul,integral_neg] at he
  unfold moment profile
  linarith only [he]

lemma positive_side : 4/9 ≤ moment (profile P a b) := by
  have hle : (∫ t in Icc (0:ℝ) 1, 0+2/3*t+(1/3)*t^2) ≤
      ∫ t in Icc (0:ℝ) 1, t * profile P a b t := by
    refine setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
      (h.balanced.1.mono_set Icc_subset_Ici_self) measurableSet_Icc ?_
    intro t ht
    linarith only [mul_le_mul_of_nonneg_left (h.front_profile ht) ht.1]
  rw [quadratic_int zero_le_one] at hle
  have hnon : 0 ≤ ∫ t in Ici (1:ℝ), t * profile P a b t := by
    apply setIntegral_nonneg measurableSet_Ici
    intro t ht
    exact mul_nonneg (zero_le_one.trans ht) measureReal_nonneg
  rw [moment,side_split h.balanced.1 zero_le_one]
  linarith only [hle,hnon]

lemma negative_side : moment (fun t => profile P a b (-t)) < 4/9 := by
  let f := fun t => t * profile P a b (-t)
  have hi : IntegrableOn f (Ici 0) volume := h.balanced.2.1
  have hj : IntegrableOn f (Ici (177/200)) volume :=
    hi.mono_set (Ici_subset_Ici.mpr (by norm_num))
  have h₁ : (∫ t in Icc (0:ℝ) (177/200), f t) ≤
      ∫ t in Icc (0:ℝ) (177/200), 0+(13/15)*t+(-2/15)*t^2 := by
    refine setIntegral_mono_on (hi.mono_set Icc_subset_Ici_self)
      (Continuous.integrableOn_Icc (by fun_prop)) measurableSet_Icc ?_
    intro t ht
    have hw : profile P a b (-t) ≤ 13/15-2/15*t := by
      rcases lt_or_ge 0 (profile P a b (-t)) with hh|hh
      · exact (h.lower_profile ht.1 hh).1
      · linarith only [hh,ht.2]
    unfold f
    linarith only [mul_le_mul_of_nonneg_left hw ht.1]
  have h₂ : (∫ t in Ici (177/200:ℝ), f t) ≤
      ∫ t in Icc (177/200:ℝ) (31/22), 0+(31/25)*t+(-22/25)*t^2 := by
    refine majorize_head hj (by norm_num) (by fun_prop) ?_ ?_
    · intro t ht
      have ht' : 0 ≤ t := by linarith [ht.1]
      have hw : profile P a b (-t) ≤ 31/25-22/25*t := by
        rcases lt_or_ge 0 (profile P a b (-t)) with hh|hh
        · exact (h.lower_profile ht' hh).2 ht.1
        · linarith only [hh,ht.2]
      unfold f
      linarith only [mul_le_mul_of_nonneg_left hw ht']
    · intro t ht
      have ht' : 0 ≤ t := by linarith
      apply mul_nonpos_of_nonneg_of_nonpos ht'
      by_contra! hh
      linarith only [hh,(h.lower_profile ht' hh).2 (by linarith),ht]
  rw [quadratic_int (by norm_num : (0:ℝ) ≤ 177/200)] at h₁
  rw [quadratic_int (by norm_num : (177/200:ℝ) ≤ 31/22)] at h₂
  change (∫ t in Ici (0:ℝ), f t) < _
  rw [side_split hi (by norm_num : (0:ℝ) ≤ 177/200)]
  linarith only [h₁,h₂]

theorem impossible : False := by
  exact h.negative_side.not_ge (h.balanced.2.2 ▸ h.positive_side)

end Miss
end PentMix.Table.Nine
