import NineSlice

noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Nine
open Normalize Slide Chord
namespace Miss

variable {P : Set E} {a b : E} {p q t x z : ℝ} (h : Miss P a b p q)
include h

lemma independent : det 0 (a-b) (b-centroid P) ≠ 0 := by
  intro hd
  have hn : (0:E) ≠ a-b := by
    intro he
    have hm : 1 ∈ sec P a b 0 := by
      change point P a b 1 0 ∈ P
      rw [point,frame_xy,← he,smul_zero,zero_smul,add_zero,add_zero]
      exact Pair.centroid_mem h.hp
    linarith only [(h.side_range hm).2,h.lengths.1,h.lengths.2.2]
  obtain ⟨k,hk⟩ := flat_parameter hn hd
  rw [smul_zero,zero_add] at hk
  have move {l : ℝ} (hl : l ∈ sec P a b 1) : l+k ∈ sec P a b 0 := by
    change point P a b l 1 ∈ P at hl
    change point P a b (l+k) 0 ∈ P
    rw [point,frame_xy,one_smul,hk] at hl
    rw [point,frame_xy,zero_smul,add_zero,add_smul,← add_assoc]
    exact hl
  linarith only [(h.side_range (move h.at_a)).2,(h.side_range (move h.at_b)).1,h.lengths.2.2]

lemma retreat (ht : 177/200 ≤ t) (hx : x ∈ sec P a b (-t)) (hz : z ∈ sec P a b (-t)) :
    z < -(53/20) * leftEnd p q * (t-1/2) ∨ (53/20) * rightEnd p q * (t-1/2) < x+t := by
  let u := (p+q-1/2)/(t-1/2)
  have hd : 0 < t-1/2 := by linarith
  have hu : 0 < u := div_pos (sub_pos.mpr h.lo) hd
  have hv : 0 ≤ 1-u := sub_nonneg.mpr ((div_le_one hd).mpr (by linarith [h.hi]))
  have he : u * (t-1/2) = p+q-1/2 := div_mul_cancel₀ _ hd.ne'
  have hw : u * -t + (1-u)*(-1/2) = -(p+q) := by linarith only [he]
  have hl := sec_mix h.hp hx h.back_a hu.le hv (by ring)
    (show u*x+(1-u)*(-1/2) = u*x-(1-u)/2 by ring) hw
  have hr := sec_mix h.hp hz h.back_b hu.le hv (by ring)
    (show u*z+(1-u)*0 = u*z by ring) hw
  have ha : -p ∉ Icc (u*x-(1-u)/2) (u*z) := fun h' => h.neg (sec_interval h.hp hl hr h')
  have hB : (53/20) * (p+q-1/2) ≤ 27/197+(p+q) := by linarith [h.hi]
  have hD : 27/197+(p+q) ≠ 0 := by linarith [h.lo]
  rcases le_or_gt (u*x-(1-u)/2) (-p) with h₁ | h₁
  · left
    have h₂ : u*z < -p := lt_of_not_ge (fun hh => ha ⟨h₁,hh⟩)
    have h₃ : leftEnd p q * (27/197+(p+q)) = p := div_mul_cancel₀ p hD
    apply lt_of_mul_lt_mul_left _ hu.le
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_left hB h.lengths.1.le,
      congrArg (fun r => leftEnd p q * r) he]
  · right
    have h₂ : q < u*(x+t) := by linarith only [h₁,he]
    have h₃ : rightEnd p q * (27/197+(p+q)) = q := div_mul_cancel₀ q hD
    apply lt_of_mul_lt_mul_left _ hu.le
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_left hB h.lengths.2.1.le,
      congrArg (fun r => rightEnd p q * r) he]

lemma tail_width (ht : 177/200 ≤ t) (hx : x ∈ sec P a b (-t)) (hz : z ∈ sec P a b (-t))
    (hxz : x ≤ z) : z-x ≤ 31/25 - (22/25)*t := by
  have ht' : 0 ≤ t := by linarith
  have ha : ∃ l : ℝ, 0 < l ∧ l ≤ 8/15 ∧ z-x < l * (93/40-(33/20)*t) := by
    rcases h.retreat ht hx hz with h₁ | h₁
    · exact ⟨leftEnd p q,h.lengths.1,h.individual.1,
        by linarith only [h₁,(h.below ht' hx).1]⟩
    · exact ⟨rightEnd p q,h.lengths.2.1,h.individual.2,
        by linarith only [h₁,(h.below ht' hz).2]⟩
  obtain ⟨l,hl,hl',he⟩ := ha
  have h₀ : 0 < 93/40-(33/20)*t := pos_of_mul_pos_right ((sub_nonneg.mpr hxz).trans_lt he) hl.le
  linarith only [he,mul_le_mul_of_nonneg_right hl' h₀.le]

def profile (P : Set E) (a b : E) := width P (centroid P) (a-b) (b-centroid P)

lemma front_profile (ht : t ∈ Icc (0:ℝ) 1) : (2+t)/3 ≤ profile P a b t := by
  have he := measureReal_mono (μ:=volume) (h.front ht)
    (section_compact h.independent h.hp.1 (centroid P) t).measure_lt_top.ne
  rw [Real.volume_real_Icc,max_eq_left (by linarith [ht.1])] at he
  change (2+t)/3 ≤ volume.real (sec P a b t)
  linarith only [he]

lemma lower_profile (ht : 0 ≤ t) (hw : 0 < profile P a b (-t)) :
    profile P a b (-t) ≤ 13/15 - (2/15)*t ∧
    (177/200 ≤ t → profile P a b (-t) ≤ 31/25 - (22/25)*t) := by
  have he : (sec P a b (-t)).Nonempty := nonempty_width hw
  obtain ⟨l,k,hl,hk⟩ := interval_form
    (section_compact h.independent h.hp.1 (centroid P) (-t))
    (section_convex h.hp.2.1 _ _ _ _) he
  change sec P a b (-t) = Icc l k at hk
  have hx : l ∈ sec P a b (-t) := by rw [hk];exact left_mem_Icc.mpr hl
  have hz : k ∈ sec P a b (-t) := by rw [hk];exact right_mem_Icc.mpr hl
  have hval : profile P a b (-t) = k-l := by
    change volume.real (sec P a b (-t)) = _
    rw [hk,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hl)]
  rw [hval]
  exact ⟨h.base_width ht hx hz,fun h' => h.tail_width h' hx hz hl⟩

end Miss
end PentMix.Table.Nine
