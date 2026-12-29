import SkipFrame
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Skip
open Local Normalize
variable {P : Set E} {o a b c d : E} {u v p q : ℝ}

lemma basis_identity (h : det o b c ≠ 0) (x : E) :
    frame o (b-o) (c-o) (xy (det o x c/det o b c) (det o b x/det o b c)) = x := by
  rw [frame_xy]
  ext i
  simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  field_simp
  have hu := det_coords o b c x i
  have hv := congrArg (fun w : ℝ => w * o i) (det_split o b c x)
  rw [det_swap o c x] at hu hv
  rw [det_last_swap o c x]
  linarith only [hu,hv]

def core (u v p q : ℝ) := region (model u v p q)

lemma as_hull : core u v p q =
    hull5 (xy 0 0) (xy u (-p)) (xy 1 0) (xy 0 1) (xy (-q) v) := rfl

lemma recover (hp : IsPentagon P) (h : Cycle P o a b c d) :
    frame o (b-o) (c-o) '' core (det o a c / det o b c) (det o b d / det o b c)
      (det o a b / det o b c) (det o c d / det o b c) = P := by
  have ha := basis_identity h.acd.ne' a
  have hd := basis_identity h.acd.ne' d
  rw [det_last_swap o a b,neg_div] at ha
  rw [det_last_swap o c d,neg_div] at hd
  have hb : frame o (b-o) (c-o) (xy 1 0) = b := by rw [frame_xy,one_smul,zero_smul]; abel
  have hc : frame o (b-o) (c-o) (xy 0 1) = c := by rw [frame_xy,zero_smul,one_smul]; abel
  rw [as_hull,frame_hull5,ha,hb,hc,hd,frame_xy,zero_smul,zero_smul,add_zero,add_zero,
    hull5,← h.vertices,hp.hull]

lemma parameters (h : Cycle P o a b c d) (hm : Largest o a b c d) :
    Shape (det o a c / det o b c) (det o b d / det o b c)
      (det o a b / det o b c) (det o c d / det o b c) := by
  obtain ⟨h1,h2,h3,h4⟩ := hm
  have ht := h.acd
  refine ⟨div_pos h.abd ht,div_pos h.ace ht,div_pos h.abc ht,div_pos h.ade ht,
    (div_le_one ht).mpr h1,(div_le_one ht).mpr h2,?_,?_,?_⟩
  · field_simp
    have he : det o a c*det o b d-det o a b*det o c d = det o a d*det o b c := by
      unfold det;ring
    linarith only [he,mul_pos h.abe ht]
  · field_simp
    have he : det o a b*(det o b c+det o c d)+det o b d*(det o b c-det o a c) =
        det a b d*det o b c := by unfold det;ring
    linarith only [he,mul_le_mul_of_nonneg_right h3 ht.le]
  field_simp
  have he : det o c d*(det o b c+det o a b)+det o a c*(det o b c-det o b d) =
      det a c d*det o b c := by unfold det;ring
  linarith only [he,mul_le_mul_of_nonneg_right h4 ht.le]

lemma swap_image (o r s : E) :
    frame o s r '' core v u q p = frame o r s '' core u v p q := by
  have ht (x y : ℝ) : frame o s r (xy x y) = frame o r s (xy y x) := by
    rw [frame_xy,frame_xy];abel
  rw [as_hull,as_hull,frame_hull5,frame_hull5,ht,ht,ht,ht,ht]
  unfold hull5
  congr 1
  ext x
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

theorem normalized (hp : IsPentagon P) :
    ∃ u v p q : ℝ, Shape u v p q ∧ q ≤ p ∧
      ∃ o r s, det 0 r s ≠ 0 ∧ frame o r s '' core u v p q = P := by
  obtain ⟨o,a,b,c,d,h,hm⟩ := largest hp
  have ht := parameters h hm
  have he := recover hp h
  have hd : det 0 (b-o) (c-o) ≠ 0 := by simpa [det] using h.acd.ne'
  rcases le_total (det o c d / det o b c) (det o a b / det o b c) with hk|hk
  · exact ⟨_,_,_,_,ht,hk,o,b-o,c-o,hd,he⟩
  exact ⟨_,_,_,_,ht.swap,hk,o,c-o,b-o,by rw [det_last_swap,neg_ne_zero]; exact hd,
    (swap_image o (b-o) (c-o)).trans he⟩

theorem transfer {n : ℕ} (hp : IsPentagon P) (h : Mix (core u v p q) n)
    {o r s : E} (hd : det 0 r s ≠ 0) (he : frame o r s '' core u v p q = P) : Mix P n := by
  have hv := frame_joint (o:=o) hd h
  rw [he] at hv
  rw [Mix,← hv.sum_eq_centroid hp]
  exact hv

theorem ratio_bound (hp : IsPentagon P) :
    ∃ o a b c d, Cycle P o a b c d ∧ Largest o a b c d ∧
      |det o a b/det o b c - det o c d/det o b c| ≤
        5 - (twice o a b c d / det o b c)^2 := by
  obtain ⟨o,a,b,c,d,h,hm⟩ := largest hp
  refine ⟨_,_,_,_,_,h,hm,?_⟩
  rw [show twice o a b c d / det o b c = 1+det o a b/det o b c+det o c d/det o b c by
    unfold twice
    have h0 := h.acd
    field_simp
    ring]
  exact (parameters h hm).area_bound

end PentMix.Table.Skip
