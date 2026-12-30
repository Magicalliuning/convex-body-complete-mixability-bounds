import OctChoice

/-! Beyond an explicit negative height the excluded point cuts down the
available width. Only a short initial interval remains for interpolation. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Eight
open Normalize Slide Chord
open PentMix.Table.Nine (point sec sec_mix sec_interval)

variable {P : Set E} {a b : E} {p q t x z L R : ℝ}

def front (P : Set E) (a b : E) := width P (centroid P) (a-b) (b-centroid P)
def back (P : Set E) (a b : E) := fun t => front P a b (-t)
def cap (B t : ℝ) := 1011/1000-979/1000*(t-B)

namespace Band
variable (h : Band P a b p q L R)
include h

lemma tail_width (ht : spanY p q+1/15 ≤ t)
    (hx : x ∈ sec P a b (-t)) (hz : z ∈ sec P a b (-t)) (hxz : x ≤ z) :
    z-x ≤ large L R * cap (spanY p q) t := by
  let B := spanY p q
  let K := cap B t
  have ht' : p+q ≤ t := by
    unfold spanY dsum at ht
    linarith only [h.hi,ht]
  let u := (p+q-1/2)/(t-1/2)
  have hd : 0 < t-1/2 := by linarith [h.lo]
  have hu : 0 < u := div_pos (sub_pos.mpr h.lo) hd
  have hv : 0 ≤ 1-u := sub_nonneg.mpr ((div_le_one hd).mpr (by linarith))
  have he : u*(t-1/2)=p+q-1/2 := div_mul_cancel₀ _ hd.ne'
  have hw : u * -t + (1-u)*(-1/2) = -(p+q) := by linarith only [he]
  have hl := sec_mix h.hp hx h.toExcluded.back_a hu.le hv (by ring)
    (show u*x+(1-u)*(-1/2) = u*x-(1-u)/2 by ring) hw
  have hr := sec_mix h.hp hz h.toExcluded.back_b hu.le hv (by ring)
    (show u*z+(1-u)*0 = u*z by ring) hw
  have hnot : -p ∉ Icc (u*x-(1-u)/2) (u*z) :=
    fun h' => h.neg (sec_interval h.hp hl hr h')
  have hlin : u*(1+t-K) ≤ 50/939+(p+q) := by
    have hs := mul_nonneg hv (sub_nonneg.mpr h.bounds.2.2.2)
    unfold K cap B spanY dsum
    unfold spanY dsum at hs
    linarith only [hu,hs,he,h.hi]
  have h₀ : 0 ≤ t := by linarith [h.lo]
  have ha : ∃ l, 0 < l ∧ l ≤ large L R ∧ z-x < l*K := by
    rcases le_or_gt (u*x-(1-u)/2) (-p) with h₁|h₁
    · have h₂ : u*z < -p := lt_of_not_ge fun hh => hnot ⟨h₁,hh⟩
      have hL : 0 < L := by linarith [h.loL]
      refine ⟨L,hL,large_left L R,?_⟩
      apply lt_of_mul_lt_mul_left _ hu.le
      linarith only [h₂,h.capL,mul_le_mul_of_nonneg_right hlin hL.le,
        mul_le_mul_of_nonneg_left (h.down h₀ hx).1 hu.le]
    · have h₂ : q < u*(x+t) := by linarith only [h₁,he]
      have hR : 0 < R := by linarith [h.loR]
      refine ⟨R,hR,large_right L R,?_⟩
      apply lt_of_mul_lt_mul_left _ hu.le
      linarith only [h₂,h.capR,mul_le_mul_of_nonneg_right hlin hR.le,
        mul_le_mul_of_nonneg_left (h.down h₀ hz).2 hu.le]
  obtain ⟨l,hl,hl',he'⟩ := ha
  have hk : 0 < K := pos_of_mul_pos_right ((sub_nonneg.mpr hxz).trans_lt he') hl.le
  exact he'.le.trans (mul_le_mul_of_nonneg_right hl' hk.le)

lemma back_limit (ht : 0 ≤ t) (hw : 0 < back P a b t) :
    back P a b t ≤ L+R-(1-(L+R))*t ∧
    (spanY p q+1/15 ≤ t → back P a b t ≤ large L R * cap (spanY p q) t) := by
  have he : (sec P a b (-t)).Nonempty := nonempty_width hw
  obtain ⟨l,k,hl,hk⟩ := interval_form
    (section_compact h.toExcluded.independent h.hp.1 (centroid P) (-t))
    (section_convex h.hp.2.1 _ _ _ _) he
  change sec P a b (-t) = Icc l k at hk
  have hx : l ∈ sec P a b (-t) := by rw [hk];exact left_mem_Icc.mpr hl
  have hz : k ∈ sec P a b (-t) := by rw [hk];exact right_mem_Icc.mpr hl
  have hval : back P a b t = k-l := by
    change volume.real (sec P a b (-t)) = _
    rw [hk,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hl)]
  rw [hval]
  exact ⟨by linarith only [(h.down ht hx).1,(h.down ht hz).2],fun h' => h.tail_width h' hx hz hl⟩

lemma concave (hx : x ≤ t) (hz : t ≤ z) (hx' : 0 < back P a b x) (hz' : 0 < back P a b z) :
    (z-t)*back P a b x + (t-x)*back P a b z ≤ (z-x)*back P a b t := by
  have he := through_sections h.hp h.toExcluded.independent (neg_le_neg hz) (neg_le_neg hx)
    (nonempty_width hz') (nonempty_width hx')
  unfold back front at *
  linarith only [he]

lemma paired_cap (ht : t ∈ Icc (spanY p q) (spanY p q+1/15)) :
    back P a b t + back P a b (2*(spanY p q+1/15)-t) ≤
      2*(large L R * cap (spanY p q) (spanY p q+1/15))+1/200 := by
  let B := spanY p q
  let m := B+1/15
  let y := 2*m-t
  have hB : 0 ≤ B := by unfold B;linarith [h.bounds.2.2.1]
  have hy : m ≤ y := by unfold y m B;linarith only [ht.2]
  have hu : L+R ≤ 2*large L R := by unfold large; linarith [abs_nonneg (R-L)]
  have hbase (s : ℝ) (hs : B ≤ s) : back P a b s ≤ 19/20*(L+R) := by
    rcases le_or_gt (back P a b s) 0 with h₀|h₀
    · exact h₀.trans (by linarith [h.bounds.1])
    have hw := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1-(L+R) by linarith [h.bounds.2.1])
    unfold B at hw
    linarith only [(h.back_limit (hB.trans hs) h₀).1,h.short_side,hw]
  have hline : 19/20*(L+R) ≤ 2*(large L R * cap B m)+1/200 := by
    unfold cap m
    linarith only [hu,h.bounds.2.1]
  have hm : back P a b m ≤ large L R * cap B m := by
    rcases le_or_gt (back P a b m) 0 with h₀|h₀
    · refine h₀.trans (mul_nonneg (by linarith [h.bounds.1]) ?_)
      unfold cap m
      linarith
    exact (h.back_limit (by unfold m;linarith) h₀).2 le_rfl
  change back P a b t + back P a b y ≤ 2*(large L R * cap B m)+1/200
  rcases le_or_gt (back P a b t) 0 with h₀|h₀
  · linarith only [h₀,hbase y (ht.1.trans (ht.2.trans hy)),hline]
  rcases le_or_gt (back P a b y) 0 with h₁|h₁
  · linarith only [h₁,hbase t ht.1,hline]
  rcases lt_or_eq_of_le (show t ≤ m from ht.2) with ht'|ht'
  · have hh := h.concave ht'.le hy h₀ h₁
    have hs : back P a b t + back P a b y ≤ 2*back P a b m := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr ht')
      unfold y at hh ⊢
      linarith only [hh]
    linarith
  · rw [ht',show y=m by unfold y;rw [ht'];ring]
    linarith

end Band
end PentMix.Table.Eight
