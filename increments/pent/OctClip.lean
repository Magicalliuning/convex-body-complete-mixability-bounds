import OctTail

/-! Compare a section with a reflected section across their common midpoint. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Eight
open Normalize Slide Chord Pair
open PentMix.Table.Nine (point sec)

variable {P : Set E} {a b : E} {p q L R d s y x : ℝ}

def sumPoint (P : Set E) (a b : E) (s d : ℝ) := centroid P + point P a b s d

def cut (P : Set E) (a b : E) (s d y : ℝ) :=
  sectionAt (centroid P) (a-b) (b-centroid P) (lens P (sumPoint P a b s d)) y

def lengthAt (P : Set E) (a b : E) (s d y : ℝ) := volume.real (cut P a b s d y)

lemma cut_iff : x ∈ cut P a b s d y ↔ x ∈ sec P a b y ∧ s-x ∈ sec P a b (d-y) := by
  have he : sumPoint P a b s d - point P a b x y = point P a b (s-x) (d-y) := by
    simp only [sumPoint,point,frame_xy,sub_smul]
    abel
  change point P a b x y ∈ P ∧ sumPoint P a b s d - point P a b x y ∈ P ↔ _
  rw [he]
  rfl

def loss (L R d y : ℝ) := allowance L R - (1-(L+R))*(d/2-y)

/-- If only one endpoint needs to move by at most e, at most e units of
the original interval can be deleted. -/
lemma clip {Y : Set ℝ} {a b l r e : ℝ} (hk : IsCompact Y)
    (he : 0 ≤ e) (hl : l ≤ a+e) (hr : b-e ≤ r) (h : l ≤ a ∨ b ≤ r)
    (hy : ∀ x ∈ Icc a b, x ∈ Icc l r → x ∈ Y) :
    b-a-e ≤ volume.real Y := by
  rcases h with h|h
  · have hs : Icc a (b-e) ⊆ Y := fun x hx =>
      hy x ⟨hx.1,hx.2.trans (sub_le_self _ he)⟩ ⟨h.trans hx.1,hx.2.trans hr⟩
    have ht := measureReal_mono (μ:=volume) hs hk.measure_lt_top.ne
    rw [Real.volume_real_Icc] at ht
    exact (show b-a-e = b-e-a by ring).trans_le ((le_max_left _ _).trans ht)
  · have hs : Icc (a+e) b ⊆ Y := fun x hx =>
      hy x ⟨(le_add_of_nonneg_right he).trans hx.1,hx.2⟩ ⟨hl.trans hx.1,hx.2.trans h⟩
    have ht := measureReal_mono (μ:=volume) hs hk.measure_lt_top.ne
    rw [Real.volume_real_Icc] at ht
    exact (show b-a-e = b-(a+e) by ring).trans_le ((le_max_left _ _).trans ht)

namespace Band
variable (h : Band P a b p q L R)
include h

lemma cut_compact (s d y : ℝ) : IsCompact (cut P a b s d y) :=
  section_compact h.toExcluded.independent (lens_compact h.hp.1 _) _ _

lemma mirror (s d y : ℝ) : lengthAt P a b s d (d-y) = lengthAt P a b s d y := by
  have hf : MeasurePreserving (fun x : ℝ => s-x) volume volume :=
    (measurePreserving_add_left volume s).comp (Measure.measurePreserving_neg volume)
  have eq : cut P a b s d (d-y) = (fun x : ℝ => s-x) ⁻¹' cut P a b s d y := by
    ext x
    simp only [cut_iff,mem_preimage,sub_sub_cancel,and_comm]
  unfold lengthAt
  rw [eq,Measure.real_def,Measure.real_def,
    hf.measure_preimage (h.cut_compact s d y).measurableSet.nullMeasurableSet]

lemma height_bounds : 0 ≤ height p q ∧ height p q ≤ 2/5 := by
  unfold height
  constructor <;> linarith only [h.bounds.2.2.1,h.bounds.2.2.2]

lemma loss_nn (hy : -spanY p q ≤ y) : 0 ≤ loss L R (height p q) y := by
  have h₀ : 0 ≤ 1-(L+R) := by linarith [h.bounds.2.1]
  have hx : height p q/2-y ≤ 1 := by
    unfold height
    linarith only [hy,h.bounds.2.2.2]
  unfold loss allowance
  linarith only [mul_le_mul_of_nonneg_left hx h₀,h.gain_le]

lemma lens_interval {u v : ℝ}
    (hs : |s-shift L R (height p q)| ≤ allowance L R)
    (hy : y ∈ Icc (-spanY p q) (height p q/2))
    (hu : lowX L y ≤ u) (hv : v ≤ highX R y)
    (hi : Icc u v ⊆ sec P a b y) :
    v-u-loss L R (height p q) y ≤ lengthAt P a b s (height p q) y := by
  let d := height p q
  have hd : d/2-y ≥ 0 := sub_nonneg.mpr hy.2
  have hw := mul_nonneg (show 0 ≤ 1-(L+R) by linarith [h.bounds.2.1]) hd
  have hdy : d-y ∈ Icc (0:ℝ) 1 := by
    have hh : d+spanY p q=1 := by unfold d height;ring
    have hd' : 0 ≤ d := h.height_bounds.1
    exact ⟨by linarith only [hd,hd'],by linarith only [hh,hy.1]⟩
  let l := s-highX R (d-y)
  let r := s-lowX L (d-y)
  have h₁ : l-lowX L y = s-shift L R d-(1-(L+R))*(d/2-y) := by
    unfold l lowX highX shift
    ring
  have h₂ : highX R y-r = -(s-shift L R d)-(1-(L+R))*(d/2-y) := by
    unfold r lowX highX shift
    ring
  have hgap : |s-shift L R d| ≤ allowance L R := hs
  rw [abs_le] at hgap
  change v-u-loss L R d y ≤ volume.real (cut P a b s d y)
  refine clip (l:=l) (r:=r) (h.cut_compact _ _ _) (h.loss_nn hy.1) ?_ ?_ ?_ ?_
  · unfold loss
    linarith only [hu,h₁,hgap.2]
  · unfold loss
    linarith only [hv,h₂,hgap.1]
  · rcases le_total s (shift L R d) with hh|hh
    · exact .inl (by linarith only [hh,hu,h₁,hw])
    · exact .inr (by linarith only [hh,hv,h₂,hw])
  intro z hz hz'
  refine cut_iff.mpr ⟨hi hz,h.up hdy ?_⟩
  unfold l r at hz'
  constructor <;> linarith only [hz'.1,hz'.2]

lemma lens_negative
    (hs : |s-shift L R (height p q)| ≤ allowance L R)
    (hy : y ∈ Icc (-spanY p q) (0:ℝ)) :
    front P a b y - loss L R (height p q) y ≤ lengthAt P a b s (height p q) y := by
  by_cases he : (sec P a b y).Nonempty
  · obtain ⟨u,v,hu,hv⟩ := interval_form
      (section_compact h.toExcluded.independent h.hp.1 (centroid P) y)
      (section_convex h.hp.2.1 _ _ _ _) he
    change sec P a b y = Icc u v at hv
    have hpt : 0 ≤ -y := neg_nonneg.mpr hy.2
    have hl := (h.down hpt (show u ∈ sec P a b (- -y) by
      rw [neg_neg,hv];exact left_mem_Icc.mpr hu)).1
    have hr := (h.down hpt (show v ∈ sec P a b (- -y) by
      rw [neg_neg,hv];exact right_mem_Icc.mpr hu)).2
    change volume.real (sec P a b y) - _ ≤ _
    rw [hv,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hu)]
    exact h.lens_interval hs ⟨hy.1,hy.2.trans (div_nonneg h.height_bounds.1 (by norm_num))⟩
      (by unfold lowX;linarith only [hl]) (by unfold highX;linarith only [hr]) hv.symm.subset
  · have hzero : front P a b y ≤ 0 := le_of_not_gt fun hw => he (nonempty_width hw)
    exact (sub_nonpos.mpr (hzero.trans (h.loss_nn hy.1))).trans measureReal_nonneg

lemma lens_positive
    (hs : |s-shift L R (height p q)| ≤ allowance L R)
    (hy : y ∈ Icc (0:ℝ) (height p q/2)) :
    L+R+(1-(L+R))*y - loss L R (height p q) y ≤ lengthAt P a b s (height p q) y := by
  have hh := h.lens_interval hs
    ⟨(neg_nonpos.mpr (show 0 ≤ spanY p q by linarith [h.bounds.2.2.1])).trans hy.1,hy.2⟩
    le_rfl le_rfl (h.up ⟨hy.1,by linarith [h.height_bounds.2,hy.2]⟩)
  unfold lowX highX at hh
  linarith only [hh]

end Band
end PentMix.Table.Eight
