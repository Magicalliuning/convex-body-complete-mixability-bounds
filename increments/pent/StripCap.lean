import BoxAreas
import SupportCap

/- Two supporting linear inequalities on P give a parallelogram bound
for every possible pairing domain. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.LocalAreas
open Pair Slide Normalize
variable {P : Set E} {o r s t : E}

lemma box_finite (a b : ℝ) : volume (box a b) ≠ ⊤ := by
  have hp : (fun p : ℝ × ℝ => xy p.1 p.2) ⁻¹' box a b = Icc 0 a ×ˢ Icc 0 b := rfl
  have he := unimodular.measure_preimage (box_closed a b).measurableSet.nullMeasurableSet
  rw [hp] at he
  rw [← he]
  exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

theorem strip_cap (_hp : IsPentagon P) (o r s t : E)
    (h : ∀ p ∈ P, 0 ≤ frame o r s p 0 ∧ 0 ≤ frame o r s p 1)
    (ha : 0 ≤ frame o r s t 0 + o 0) (hb : 0 ≤ frame o r s t 1 + o 1) :
    |det 0 r s| * volume.real (lens P t) ≤
      (frame o r s t 0 + o 0) * (frame o r s t 1 + o 1) := by
  have hsub : frame o r s '' lens P t ⊆ box (frame o r s t 0 + o 0) (frame o r s t 1 + o 1) := by
    rintro _ ⟨p,hp',rfl⟩
    have he (i : Fin 2) : frame o r s p i + frame o r s (t-p) i = frame o r s t i + o i := by
      simp only [frame,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    have h₁ := h p hp'.1
    have h₂ := h (t-p) hp'.2
    exact ⟨⟨h₁.1,by linarith only [h₂.1,he 0]⟩,h₁.2,by linarith only [h₂.2,he 1]⟩
  have hl := measureReal_mono (μ:=volume) hsub (box_finite _ _)
  rw [box_area ha hb,measureReal_def,frame_image_volume,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)] at hl
  exact hl

lemma cap_union (hp : IsPentagon P) (a b c : E) :
    volume.real (lens P a ∪ lens P b ∪ lens P c) ≤
      volume.real (lens P a) + volume.real (lens P b) + volume.real (lens P c) := by
  have h {X Y : Set E} (hx : X ⊆ P) (hy : Y ⊆ P) (hm : MeasurableSet Y) :
      volume.real (X ∪ Y) ≤ volume.real X + volume.real Y := by
    have he := measureReal_union_add_inter hm (finite_part hp hx) (finite_part hp hy)
    linarith only [he,measureReal_nonneg (μ:=volume) (s:=X ∩ Y)]
  exact (h (union_subset inter_subset_left inter_subset_left) inter_subset_left
    (Pair.measurable hp.1.measurableSet c)).trans (add_le_add
      (h inter_subset_left inter_subset_left (Pair.measurable hp.1.measurableSet b)) le_rfl)

end PentMix.Table.LocalAreas
