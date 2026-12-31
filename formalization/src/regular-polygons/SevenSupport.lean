import SevenWidth
import Simplex
import Fibres
import Slice

/-! The two short columns stay below c. The first column can reach d.
A linear bound on the difference of the other two positions gives the
length constraint even on edges issuing from the tip. -/
noncomputable section
open Set MeasureTheory
namespace RegularMix.Seven
open P5 (seg seg_in col tri triangle_test fibre_test)

structure Good (x y z : ℝ) : Prop where
  ix : x ∈ Icc (0:ℝ) d
  iy : y ∈ Icc (0:ℝ) c
  iz : z ∈ Icc (0:ℝ) c
  sum : x+y+z = 3*t
  bound : y-z ≤ 5/2*(d-x)
  back : z-y ≤ 5/2*(d-x)

variable {x y z x' y' z' : ℝ}

lemma Good.swap (h : Good x y z) : Good x z y :=
  ⟨h.ix,h.iz,h.iy,by linarith [h.sum],h.back,h.bound⟩

lemma Good.first (h : Good x y z) : width x ≤ width y + width z := by
  have hs : 2*a ≤ y+z := by
    have hx := h.ix.2
    unfold a; unfold d at hx
    linarith [h.sum]
  exact (width_max x).trans (body_pair h.iy h.iz hs)

lemma Good.second (h : Good x y z) : width y ≤ width z + width x := by
  rcases le_total c x with hx|hx
  · have hl := body_lip h.iz.2 h.bound h.back
    have ht := mul_le_mul_of_nonneg_right rb.le (sub_nonneg.mpr h.ix.2)
    rw [width_tail hx]
    linarith
  · have hs : 2*a ≤ z+x := by
      have hy := h.iy.2.trans cd.le
      unfold a; unfold d at hy
      linarith [h.sum]
    exact (width_max y).trans (body_pair h.iz ⟨h.ix.1,hx⟩ hs)

lemma Good.seg_good (h : Good x y z) (k : Good x' y' z') {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) : Good (seg x x' s) (seg y y' s) (seg z z' s) := by
  refine ⟨seg_in h.ix k.ix hs, seg_in h.iy k.iy hs, seg_in h.iz k.iz hs, ?_, ?_, ?_⟩
  · unfold seg
    linear_combination (1-s)*h.sum + s*k.sum
  · unfold seg
    linarith [mul_le_mul_of_nonneg_left h.bound (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_left k.bound hs.1]
  · unfold seg
    linarith [mul_le_mul_of_nonneg_left h.back (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_left k.back hs.1]

lemma spatial {F : ℝ × ℝ → ℝ} (hf : Continuous F) (ht : Slice.Test 3 d t width F)
    (h : Good x y z) :
    0 ≤ Slice.vertical width F x + Slice.vertical width F y + Slice.vertical width F z := by
  have cf (s : ℝ) : Continuous (fun r => F (s,r)) := by fun_prop
  apply fibre_test (cf x) (cf y) (cf z) h.first h.second (by linarith [h.swap.second])
  intro p hp q hq r hr hz
  have hm (i : Fin 3) : (![x,y,z] i, ![p,q,r] i) ∈ Slice.region d width := by
    fin_cases i
    · exact ⟨h.ix,hp⟩
    · exact ⟨⟨h.iy.1,h.iy.2.trans cd.le⟩,hq⟩
    · exact ⟨⟨h.iz.1,h.iz.2.trans cd.le⟩,hr⟩
  have H := ht _ _ hm (by simp [Fin.sum_univ_three]; exact h.sum)
    (by rw [Fin.sum_univ_three]; exact hz)
  rw [Fin.sum_univ_three] at H
  exact H

lemma table {f : ℝ → ℝ} (hf : Continuous f)
    (ht : ∀ x y z, Good x y z → 0 ≤ f x + f y + f z)
    {x'' y'' z'' : ℝ}
    (h : Good x y z) (k : Good x' y' z') (l : Good x'' y'' z'')
    (hx : x ≠ x') (hy : y ≠ y') (hz : z ≠ z') :
    0 ≤ tri f x x' x'' + tri f y y' y'' + tri f z z' z'' := by
  apply triangle_test hf hx hy hz
  intro s hs u hu
  exact ht _ _ _ ((h.seg_good l hs).seg_good (k.seg_good l hs) hu)

lemma row_tip : Good d a a := by
  constructor <;> simp only [d, a, c, mem_Icc] <;> (try constructor) <;>
    linarith only [tl,tu,tsq_l,tsq_u]

lemma row_base : Good 0 j j := by
  constructor <;> simp only [d, j, c, mem_Icc] <;> (try constructor) <;>
    linarith only [tl,tu,tsq_l,tsq_u]

lemma row_left : Good 0 e c := by
  constructor <;> simp only [d, c, e, mem_Icc] <;> (try constructor) <;>
    linarith only [tl,tu,tsq_l,tsq_u]

lemma row_aux : Good e c 0 := by
  constructor <;> simp only [d, c, e, mem_Icc] <;> (try constructor) <;>
    linarith only [tl,tu,tsq_l,tsq_u]

lemma row_half : Good j j 0 := by
  constructor <;> simp only [d, j, c, mem_Icc] <;> (try constructor) <;>
    linarith only [tl,tu,tsq_l,tsq_u]

lemma row_one : Good 1 c b := by
  constructor <;> simp only [d, c, b, mem_Icc] <;> (try constructor) <;>
    linarith only [tl,tu,tsq_l,tsq_u]

lemma row_middle : Good c b 1 := by
  constructor <;> simp only [d, c, b, mem_Icc] <;> (try constructor) <;>
    linarith only [tl,tu,tsq_l,tsq_u]

lemma row_knot : Good b c 1 := by
  constructor <;> simp only [d, c, b, mem_Icc] <;> (try constructor) <;>
    linarith only [tl,tu,tsq_l,tsq_u]

end RegularMix.Seven
end
