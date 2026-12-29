import MiddleFamily

noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param
open Normalize

theorem clipped {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    shape 1 p =
    {x : E | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ x 0+x 1 ≤ 1+p} := by
  ext x
  exact ⟨fun h => below hp hq h,fun h => inside hp hq h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩

lemma ordered_image {R S : ℝ} (hs : 0 < S) (hr : S < R)
    (o r s : E) (hd : 0 < det 0 r s) : IsPentagon (frame o r s '' shape R S) := by
  rw [shape,frame_hull5]
  apply CCW.isPentagon
  have h := ccw hs hr
  constructor
  all_goals rw [frame_det];apply mul_pos hd
  · exact h.abc
  · exact h.abd
  · exact h.abe
  · exact h.acd
  · exact h.ace
  · exact h.ade
  · exact h.bcd
  · exact h.bce
  · exact h.bde
  exact h.cde

theorem image_pent {p : ℝ} (hp : 0 < p) (hq : p < 1) (o r s : E)
    (hd : det 0 r s ≠ 0) :
    IsPentagon (hull5 o (o+r) (o+r+p • s) (o+p • r+s) (o+s)) := by
  rcases lt_or_gt_of_ne hd with h|h
  · have ht := ordered_image hp hq o s r (by rw [det_last_swap];exact neg_pos.mpr h)
    rw [frame_body,add_right_comm o s,add_right_comm o (p • s)] at ht
    have he : hull5 o (o+s) (o+p • r+s) (o+r+p • s) (o+r) =
        hull5 o (o+r) (o+r+p • s) (o+p • r+s) (o+s) := by
      unfold hull5
      congr 1
      ext x
      simp only [mem_insert_iff,mem_singleton_iff]
      tauto
    rwa [he] at ht
  rw [← frame_body]
  exact ordered_image hp hq o r s h

theorem middle_result {p : ℝ} (h : p ∈ Icc (9/20:ℝ) (3/5)) (o r s : E)
    (hd : det 0 r s ≠ 0) :
    let K := hull5 o (o+r) (o+r+p • s) (o+p • r+s) (o+s)
    IsPentagon K ∧ ∀ n : ℕ, 3 ≤ n →
      OMA.S_finance_convex_body_complete_mixability.CompletelyMixable n
        (OMA.S_finance_convex_body_complete_mixability.uniformOn K) :=
  ⟨image_pent (by linarith only [h.1]) (by linarith only [h.2]) o r s hd,
    mid_images h o r s hd⟩

#check clipped
#check middle_result
#print axioms prod_eval
#print axioms positive
#print axioms from_rules
#print axioms chart_transfer
#print axioms Mid3.valid
#print axioms Mid4.valid
#print axioms Mid5.valid
#print axioms mid3
#print axioms mid4
#print axioms mid5
#print axioms mid_all
#print axioms mid_images
#print axioms clipped
#print axioms image_pent
#print axioms middle_result

end PentMix.Table.Param
