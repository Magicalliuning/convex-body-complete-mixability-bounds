import ContactBounds

/- Area formulas in the same Haar normalization as the upstream
uniform law. Used both for the comparison example and for matching. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.LocalAreas
open Slide Normalize Chord Pair
variable {p q : E} {a b c d : ℝ}

def box (a b : ℝ) := {p : E | p 0 ∈ Icc 0 a ∧ p 1 ∈ Icc 0 b}

lemma box_closed (a b : ℝ) : IsClosed (box a b) :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (0:Fin 2))).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (1:Fin 2)))

lemma box_area (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume.real (box a b) = a*b := by
  have hp : (fun p : ℝ × ℝ => xy p.1 p.2) ⁻¹' box a b = Icc 0 a ×ˢ Icc 0 b := rfl
  have he := unimodular.measure_preimage (box_closed a b).measurableSet.nullMeasurableSet
  rw [hp] at he
  change (volume.prod volume) (Icc 0 a ×ˢ Icc 0 b) = volume (box a b) at he
  rw [measureReal_def,← he,Measure.prod_prod,ENNReal.toReal_mul,← measureReal_def,
    ← measureReal_def,Real.volume_real_Icc,Real.volume_real_Icc,sub_zero,sub_zero,
    max_eq_left ha,max_eq_left hb]

lemma box_meet (a b c d : ℝ) :
    box a b ∩ box c d = box (min a c) (min b d) := by
  ext p
  simp only [box,mem_inter_iff,mem_ofPred_eq,mem_Icc,le_min_iff]
  tauto

lemma S_area : volume.real S = 1/2 := by
  let r := xy 1 0
  let s := xy 0 1
  have hd : det 0 r s = 1 := by simp [r,s,xy,det]
  have hi := (area_by_lines (show det 0 r s ≠ 0 by rw [hd];norm_num) compact_S 0).2
  have hx (x y : ℝ) : frame 0 r s (xy x y) = xy x y := by
    rw [frame_xy]
    ext j
    fin_cases j <;> simp [r,s,xy]
  have he : (fun y => volume.real (sectionAt 0 r s S y)) =
      (Icc (0:ℝ) 1).indicator (fun y => 1+(-1)*y) := by
    funext y
    by_cases hy : y ∈ Icc (0:ℝ) 1
    · have he' : sectionAt 0 r s S y = Icc 0 (1-y) := by
        ext x
        rw [sectionAt,mem_ofPred_eq,hx,mem_Icc]
        change (0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1) ↔ _
        rw [← le_sub_iff_add_le]
        exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hy.1,h.2⟩⟩
      rw [indicator_of_mem hy,he',Real.volume_real_Icc,sub_zero,max_eq_left (sub_nonneg.mpr hy.2)]
      ring
    have h0 : sectionAt 0 r s S y = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx'
      rw [sectionAt,mem_ofPred_eq,hx] at hx'
      change 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 at hx'
      exact hy ⟨hx'.2.1,by linarith only [hx'.1,hx'.2.2]⟩
    rw [indicator_of_notMem hy,h0,measureReal_empty]
  rw [he,integral_indicator measurableSet_Icc,affine_int (by norm_num : (0:ℝ) ≤ 1),hd] at hi
  norm_num at hi
  linarith only [hi]

lemma weighted_cell (p q z : E) : volume.real (cell p q z) = |det p q z| / 2 := by
  rw [measureReal_def,cell,volume_pt_image,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),← measureReal_def,S_area]
  ring

end PentMix.Table.LocalAreas
