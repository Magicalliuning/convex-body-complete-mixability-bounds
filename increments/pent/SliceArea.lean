import PThree
import Mathlib.Analysis.Convex.Join
import Mathlib.MeasureTheory.Integral.Prod

/- Cavalieri comparison for sections on a common transverse interval.
We allow points as end sections. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Slide
open Normalize

variable {o r s : E} {K A B C : Set E} {u v : ℝ}

def sectionAt (o r s : E) (K : Set E) (y : ℝ) :=
  {x : ℝ | frame o r s (xy x y) ∈ K}

def chart (o r s : E) (p : ℝ × ℝ) := frame o r s (xy p.1 p.2)

lemma regular (h : det 0 r s ≠ 0) (o : E) :
    ∃ F : (ℝ × ℝ) ≃ₜ E, ⇑F = chart o r s := by
  have hd : (lin 0 r s).det ≠ 0 := by rw [det_lin]; exact h
  let a : (ℝ × ℝ) ≃ₜ E := (Homeomorph.finTwoArrow.symm.trans
    (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm)
  let b := ((lin 0 r s).equivOfDetNeZero hd).toContinuousLinearEquiv.toHomeomorph
  refine ⟨(a.trans b).trans (Homeomorph.addRight o),?_⟩
  funext p
  rw [chart,frame_lin]
  rfl

lemma unimodular : MeasurePreserving (fun p : ℝ × ℝ => xy p.1 p.2) volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

lemma section_compact (h : det 0 r s ≠ 0) (hk : IsCompact K) (o : E) (y : ℝ) :
    IsCompact (sectionAt o r s K y) := by
  obtain ⟨F,hF⟩ := regular h o
  have ht := (F.isCompact_preimage).mpr hk
  rw [hF] at ht
  have he : sectionAt o r s K y =
      Prod.fst '' ((chart o r s ⁻¹' K) ∩ {p : ℝ × ℝ | p.2 = y}) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x,y),⟨hx,rfl⟩,rfl⟩
    rintro ⟨⟨x,t⟩,⟨hx,h₁⟩,rfl⟩
    change t=y at h₁
    subst t
    exact hx
  rw [he]
  exact (ht.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst

lemma blend_line (o r s : E) (a b y u v : ℝ) (he : u+v=1) :
    frame o r s (xy (u*a+v*b) y) =
      u • frame o r s (xy a y) + v • frame o r s (xy b y) := by
  rw [frame_xy,frame_xy,frame_xy]
  ext j
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  linear_combination -(o j+y*s j)*he

lemma section_convex (hk : Convex ℝ K) (o r s : E) (y : ℝ) :
    Convex ℝ (sectionAt o r s K y) := by
  intro x hx w hw u v hu hv he
  change frame o r s (xy (u*x+v*w) y) ∈ K
  rw [blend_line _ _ _ _ _ _ _ _ he]
  exact hk hx hw hu hv he

lemma section_ae (hk : IsCompact K) (o r s : E) :
    Measurable (fun y => volume (sectionAt o r s K y)) ∧
    (∫⁻ y, volume (sectionAt o r s K y)) =
      volume (frame o r s ⁻¹' K) := by
  have hm := hk.measurableSet.preimage (frame_cont o r s).measurable
  have hf := hm.preimage unimodular.measurable
  refine ⟨measurable_measure_prodMk_right hf,?_⟩
  exact (Measure.prod_apply_symm hf).symm.trans (unimodular.measure_preimage hm.nullMeasurableSet)

lemma area_by_lines (h : det 0 r s ≠ 0) (hk : IsCompact K) (o : E) :
    Integrable (fun y => volume.real (sectionAt o r s K y)) volume ∧
    (∫ y, volume.real (sectionAt o r s K y)) = |(det 0 r s)⁻¹| * volume.real K := by
  have hd : (lin 0 r s).det ≠ 0 := by rw [det_lin]; exact h
  obtain ⟨hm,he⟩ := section_ae hk o r s
  rw [frame_lin,preimage_comp,Measure.addHaar_preimage_linearMap volume hd,
    measure_preimage_add_right,det_lin] at he
  have hf : (∫⁻ y, volume (sectionAt o r s K y)) ≠ ⊤ := by
    rw [he]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hk.measure_lt_top.ne
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf,?_⟩
  unfold Measure.real
  rw [integral_toReal hm.aemeasurable (Filter.Eventually.of_forall
    (fun y => (section_compact h hk o y).measure_lt_top)),he,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

lemma interval_form {X : Set ℝ} (hk : IsCompact X) (hx : Convex ℝ X) (hn : X.Nonempty) :
    ∃ a b : ℝ, a ≤ b ∧ X = Icc a b := by
  have ha := hk.sInf_mem hn
  have hb := hk.sSup_mem hn
  exact ⟨_,_,csInf_le hk.bddBelow hb,subset_antisymm
    (fun _ h => ⟨csInf_le hk.bddBelow h,le_csSup hk.bddAbove h⟩)
    (hx.ordConnected.out ha hb)⟩

lemma interval_sum {X Y Z : Set ℝ} (hx : IsCompact X) (hy : IsCompact Y) (hz : IsCompact Z)
    (h₁ : Convex ℝ X) (h₂ : Convex ℝ Y) (h₃ : Convex ℝ Z)
    (hn : X.Nonempty ↔ Y.Nonempty) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : ∀ x ∈ X, ∀ y ∈ Y, u*x+v*y ∈ Z) :
    u * volume.real X + v * volume.real Y ≤ volume.real Z := by
  by_cases ht : X.Nonempty
  · obtain ⟨a,b,hab,rfl⟩ := interval_form hx h₁ ht
    obtain ⟨c,d,hcd,rfl⟩ := interval_form hy h₂ (hn.mp ht)
    have he : Icc (u*a+v*c) (u*b+v*d) ⊆ Z := h₃.ordConnected.out
      (hp _ (left_mem_Icc.mpr hab) _ (left_mem_Icc.mpr hcd))
      (hp _ (right_mem_Icc.mpr hab) _ (right_mem_Icc.mpr hcd))
    apply le_trans _ (measureReal_mono he hz.measure_lt_top.ne)
    have h' := add_le_add (mul_le_mul_of_nonneg_left hab hu) (mul_le_mul_of_nonneg_left hcd hv)
    rw [Real.volume_real_Icc,Real.volume_real_Icc,Real.volume_real_Icc,
      max_eq_left (sub_nonneg.mpr hab),max_eq_left (sub_nonneg.mpr hcd),
      max_eq_left (sub_nonneg.mpr h')]
    exact le_of_eq (by ring)
  have hy' := mt hn.mpr ht
  rw [not_nonempty_iff_eq_empty.mp ht,not_nonempty_iff_eq_empty.mp hy']
  simp [measureReal_nonneg]

theorem parallel (h : det 0 r s ≠ 0) (o : E)
    (ha : IsCompact A) (hb : IsCompact B) (hc : IsCompact C)
    (va : Convex ℝ A) (vb : Convex ℝ B) (vc : Convex ℝ C)
    (hn : ∀ y, (sectionAt o r s A y).Nonempty ↔ (sectionAt o r s B y).Nonempty)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u+v=1)
    (hp : ∀ y x z : ℝ, frame o r s (xy x y) ∈ A → frame o r s (xy z y) ∈ B →
      u • frame o r s (xy x y) + v • frame o r s (xy z y) ∈ C) :
    u * volume.real A + v * volume.real B ≤ volume.real C := by
  obtain ⟨hi,hi'⟩ := area_by_lines h ha o
  obtain ⟨hj,hj'⟩ := area_by_lines h hb o
  obtain ⟨hl,hl'⟩ := area_by_lines h hc o
  have he := integral_mono ((hi.const_mul u).add (hj.const_mul v)) hl
    (fun y => interval_sum (section_compact h ha o y) (section_compact h hb o y)
      (section_compact h hc o y) (section_convex va o r s y) (section_convex vb o r s y)
      (section_convex vc o r s y) (hn y) hu hv (by
        intro x hx z hz
        change frame o r s (xy (u*x+v*z) y) ∈ C
        rw [blend_line _ _ _ _ _ _ _ _ hw]
        exact hp y x z hx hz))
  simp only [Pi.add_apply] at he
  rw [integral_add (hi.const_mul u) (hj.const_mul v),integral_const_mul,integral_const_mul,
    hi',hj',hl'] at he
  apply le_of_mul_le_mul_left _ (abs_pos.mpr (inv_ne_zero h))
  linarith only [he]

end PentMix.Table.Slide
