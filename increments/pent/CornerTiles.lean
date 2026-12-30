import CornerCover
import CornerFarkas

/-! Rational rectangular cells on the bounded shape square. Coverage is
proved by the inverse map, with no search over a floating mesh. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Corner
open Skew SkewOut SkewFiveFast Bi

structure Span where
  l : ℤ
  h : ℤ
  d : ℤ
  left : 0 ≤ l
  width : l < h
  right : h ≤ d

def Span.low (s : Span) : ℝ := s.l / (s.d:ℝ)
def Span.high (s : Span) : ℝ := s.h / (s.d:ℝ)

lemma Span.pos (s : Span) : 0 < (s.d:ℝ) := by
  exact_mod_cast lt_of_le_of_lt s.left (s.width.trans_le s.right)

lemma Span.low0 (s : Span) : 0 ≤ s.low := div_nonneg (by exact_mod_cast s.left) s.pos.le

lemma Span.lt (s : Span) : s.low < s.high :=
  div_lt_div_of_pos_right (by exact_mod_cast s.width) s.pos

lemma Span.high1 (s : Span) : s.high ≤ 1 := (div_le_one s.pos).mpr (by exact_mod_cast s.right)

lemma Span.axis_in (s : Span) {x : ℝ} (hx : 0 < x) : axis s.low s.high x ∈ Ioo (0:ℝ) 1 :=
  ⟨s.low0.trans_lt (axis_mem s.lt hx).1,(axis_mem s.lt hx).2.trans_le s.high1⟩

def Span.snum (s : Span) : Poly := [[s.l],[s.h]]
def Span.sden (s : Span) : Poly := [[s.d],[s.d]]
def Span.rnum (s : Span) : Poly := [[s.l,s.h]]
def Span.rden (s : Span) : Poly := [[s.d,s.d]]

lemma Span.form (s : Span) {x : ℝ} (hx : 0 < x) :
    axis s.low s.high x = ((s.l:ℝ)+x*s.h)/(s.d+x*(s.d:ℝ)) := by
  have hd := s.pos
  rw [axis,Span.low,Span.high]
  field_simp

lemma Span.sformula (s : Span) {x y : ℝ} (hx : 0 < x) :
    0 < val x y s.sden ∧ axis s.low s.high x = val x y s.snum / val x y s.sden := by
  have hd := s.pos
  simp only [Span.sden,Span.snum,val,atR,mul_zero,add_zero,s.form hx]
  exact ⟨by positivity,trivial⟩

lemma Span.rformula (s : Span) {x y : ℝ} (hy : 0 < y) :
    0 < val x y s.rden ∧ axis s.low s.high y = val x y s.rnum / val x y s.rden := by
  have hd := s.pos
  simp only [Span.rden,Span.rnum,val,atR,mul_zero,add_zero,s.form hy]
  exact ⟨by positivity,trivial⟩

structure Fits (C : Chart) (s r : Span) : Prop where
  first : Bi.eq (times C.u (plus s.sden s.snum)) (times C.r s.sden) = true
  second : Bi.eq (times C.v (plus (times (plus (plus s.sden s.sden) s.snum)
    (subP r.rden r.rnum)) (times s.sden r.rnum)))
    (times C.r (times s.sden (subP r.rden r.rnum))) = true

lemma recover_axis {s r t u d l a b : ℝ} (hs : 0 < s) (hr : r ∈ Ioo (0:ℝ) 1)
    (ht : 0 < t) (hd : 0 < d) (ha : 0 < a) (he : s = l/d) (hf : r = b/a)
    (hc : u*(d+l) = t*d) :
    u/t = uCoord s ∧
      ∀ v, v*((d+d+l)*(a-b)+d*b)=t*(d*(a-b)) → v/t = vCoord s r := by
  have hl : 0 < l := by simpa only [zero_mul] using (lt_div_iff₀ hd).mp (show 0 < l/d by rw [← he]; exact hs)
  have hb : 0 < b := by simpa only [zero_mul] using (lt_div_iff₀ ha).mp (show 0 < b/a by rw [← hf]; exact hr.1)
  have hab : 0 < a-b := sub_pos.mpr ((div_lt_one ha).mp (hf ▸ hr.2))
  obtain ⟨hu,hv⟩ := coords hs hr
  rw [hu,hv,he,hf]
  constructor
  · field_simp
    linarith only [hc]
  intro v hw
  have hh : 1-b/a = (a-b)/a := by field_simp
  rw [hh]
  field_simp
  linarith only [hw]

theorem Fits.coordinates {C : Chart} (hC : Sound C) {s r : Span} (h : Fits C s r)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    shapePoint C x y =
      (uCoord (axis s.low s.high x), vCoord (axis s.low s.high x) (axis r.low r.high y)) := by
  have hu := Bi.verified _ _ h.first x y
  have hv := Bi.verified _ _ h.second x y
  simp only [times_apply,plus_apply,val_subP] at hu hv
  obtain ⟨hd,he⟩ := s.sformula (y:=y) hx
  obtain ⟨ha,hf⟩ := r.rformula (x:=x) hy
  have h₀ : 0 < val x y C.r := (hC.ready hx hy).size.r0
  obtain ⟨h₁,h₂⟩ := recover_axis (s.axis_in hx).1 (r.axis_in hy) h₀ hd ha he hf hu
  exact Prod.ext h₁ (h₂ _ hv)

theorem Farkas.patch {m k : ℕ} {C : Chart} {q : Packet m k} {s r : Span}
    (h : Farkas C q) (hfit : Fits C s r) : Patch s.low s.high r.low r.high := by
  apply patch_of_quadrant s.low0 r.low0 r.high1
  intro x y hx hy
  have hl := h.unit hx hy
  rw [hfit.coordinates h.valid hx hy] at hl
  exact hl

end PentMix.Table.Param.Corner
