import BiMatch

/- Every internal edge cancels. The coefficient on the outer boundary
is the strictly positive polynomial denom. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Skew
open Normalize Bi Data Twin

lemma edge01 (x y : ℝ) : val x y (plus (plus c0 (plus c2 c8)) (plus (plus c16 c21) (plus c26 (minus denom)))) = 0 :=
  Bi.zero _ (by decide +kernel) x y

lemma edge02 (x y : ℝ) : val x y (plus (plus (minus c0) (minus c16)) (plus c18 c28)) = 0 :=
  Bi.zero _ (by decide +kernel) x y

lemma edge03 (x y : ℝ) : val x y (plus (plus c6 (minus c7)) (plus c22 (minus c27))) = 0 :=
  Bi.zero _ (by decide +kernel) x y

lemma edge04 (x y : ℝ) : val x y (plus (plus (minus c6) (plus (minus c19) (minus c21))) (plus (plus (minus c22) (minus c23)) (plus (minus c28) denom))) = 0 :=
  Bi.zero _ (by decide +kernel) x y

lemma edge05 (x y : ℝ) : val x y (plus (minus c8) (plus (minus c18) c23)) = 0 :=
  Bi.zero _ (by decide +kernel) x y

lemma edge06 (x y : ℝ) : val x y (plus (plus (minus c2) c7) (plus c19 (plus (minus c26) c27))) = 0 :=
  Bi.zero _ (by decide +kernel) x y

lemma edge12 (x y : ℝ) : val x y (plus (plus c0 (plus c9 c16)) (plus c24 (plus c29 (minus denom)))) = 0 :=
  Bi.zero _ (by decide +kernel) x y

lemma edge14 (x y : ℝ) : val x y (plus c21 (minus c29)) = 0 :=
  Bi.zero _ (by decide +kernel) x y

lemma edge15 (x y : ℝ) : val x y (plus c8 (minus c9)) = 0 :=
  Bi.zero _ (by decide +kernel) x y

lemma edge16 (x y : ℝ) : val x y (plus c2 (plus (minus c24) c26)) = 0 :=
  Bi.zero _ (by decide +kernel) x y

lemma edge23 (x y : ℝ) : val x y (plus (plus c3 c25) (plus c30 (minus denom))) = 0 :=
  Bi.zero _ (by decide +kernel) x y

lemma edge24 (x y : ℝ) : val x y (plus (plus c28 c29) (plus (minus c30) c31)) = 0 :=
  Bi.zero _ (by decide +kernel) x y

lemma edge25 (x y : ℝ) : val x y (plus (plus (minus c3) c9) (plus c18 (minus c31))) = 0 :=
  Bi.zero _ (by decide +kernel) x y

lemma edge26 (x y : ℝ) : val x y (plus c24 (minus c25)) = 0 :=
  Bi.zero _ (by decide +kernel) x y

lemma edge34 (x y : ℝ) : val x y (plus (plus c4 (plus c6 c20)) (plus c22 (plus c30 (minus denom)))) = 0 :=
  Bi.zero _ (by decide +kernel) x y

lemma edge35 (x y : ℝ) : val x y (plus c3 (minus c4)) = 0 :=
  Bi.zero _ (by decide +kernel) x y

lemma edge36 (x y : ℝ) : val x y (plus (plus (minus c7) (minus c20)) (plus c25 (minus c27))) = 0 :=
  Bi.zero _ (by decide +kernel) x y

lemma edge45 (x y : ℝ) : val x y (plus c4 (plus (minus c23) c31)) = 0 :=
  Bi.zero _ (by decide +kernel) x y

lemma edge46 (x y : ℝ) : val x y (plus (minus c19) c20) = 0 :=
  Bi.zero _ (by decide +kernel) x y

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 8192 in
lemma identity (x y : ℝ) (F : E → E → ℝ) (hf : PathLaw F) :
    Skew.total ![site1 x y,site3 x y,site5 x y] (site0 x y) ![site0 x y,site2 x y,site4 x y,site6 x y] (base0 x y) (ray0 x y) F +
    Skew.total ![site2 x y,site4 x y,site6 x y] (site0 x y) ![site0 x y,site1 x y,site3 x y,site5 x y] (base1 x y) (ray1 x y) F =
      val x y denom * boundary F (site0 x y) (site1 x y) (site2 x y) (site3 x y) (site4 x y) := by
  unfold Skew.total
  simp only [Fin.sum_univ_four,Fin.sum_univ_three]
  change ((((0) * circulation F (site3 x y) (site5 x y) (site0 x y) + (0) * circulation F (site0 x y) (site1 x y) (site0 x y)) +
      ((-val x y c8) * circulation F (site5 x y) (site1 x y) (site0 x y) + (0) * circulation F (site0 x y) (site3 x y) (site0 x y)) +
      ((0) * circulation F (site1 x y) (site3 x y) (site0 x y) + (0) * circulation F (site0 x y) (site5 x y) (site0 x y))) +
     (((val x y c3) * circulation F (site3 x y) (site5 x y) (site2 x y) + (val x y c0) * circulation F (site0 x y) (site1 x y) (site2 x y)) +
      ((val x y c9) * circulation F (site5 x y) (site1 x y) (site2 x y) + (0) * circulation F (site0 x y) (site3 x y) (site2 x y)) +
      ((0) * circulation F (site1 x y) (site3 x y) (site2 x y) + (0) * circulation F (site0 x y) (site5 x y) (site2 x y))) +
     (((-val x y c4) * circulation F (site3 x y) (site5 x y) (site4 x y) + (0) * circulation F (site0 x y) (site1 x y) (site4 x y)) +
      ((0) * circulation F (site5 x y) (site1 x y) (site4 x y) + (val x y c6) * circulation F (site0 x y) (site3 x y) (site4 x y)) +
      ((0) * circulation F (site1 x y) (site3 x y) (site4 x y) + (0) * circulation F (site0 x y) (site5 x y) (site4 x y))) +
     (((0) * circulation F (site3 x y) (site5 x y) (site6 x y) + (val x y c2) * circulation F (site0 x y) (site1 x y) (site6 x y)) +
      ((0) * circulation F (site5 x y) (site1 x y) (site6 x y) + (-val x y c7) * circulation F (site0 x y) (site3 x y) (site6 x y)) +
      ((0) * circulation F (site1 x y) (site3 x y) (site6 x y) + (0) * circulation F (site0 x y) (site5 x y) (site6 x y)))) +
    ((((-val x y c19) * circulation F (site4 x y) (site6 x y) (site0 x y) + (0) * circulation F (site0 x y) (site2 x y) (site0 x y)) +
      ((0) * circulation F (site6 x y) (site2 x y) (site0 x y) + (0) * circulation F (site0 x y) (site4 x y) (site0 x y)) +
      ((val x y c28) * circulation F (site2 x y) (site4 x y) (site0 x y) + (0) * circulation F (site0 x y) (site6 x y) (site0 x y))) +
     (((0) * circulation F (site4 x y) (site6 x y) (site1 x y) + (-val x y c16) * circulation F (site0 x y) (site2 x y) (site1 x y)) +
      ((-val x y c24) * circulation F (site6 x y) (site2 x y) (site1 x y) + (-val x y c21) * circulation F (site0 x y) (site4 x y) (site1 x y)) +
      ((val x y c29) * circulation F (site2 x y) (site4 x y) (site1 x y) + (-val x y c26) * circulation F (site0 x y) (site6 x y) (site1 x y))) +
     (((val x y c20) * circulation F (site4 x y) (site6 x y) (site3 x y) + (0) * circulation F (site0 x y) (site2 x y) (site3 x y)) +
      ((val x y c25) * circulation F (site6 x y) (site2 x y) (site3 x y) + (-val x y c22) * circulation F (site0 x y) (site4 x y) (site3 x y)) +
      ((-val x y c30) * circulation F (site2 x y) (site4 x y) (site3 x y) + (val x y c27) * circulation F (site0 x y) (site6 x y) (site3 x y))) +
     (((0) * circulation F (site4 x y) (site6 x y) (site5 x y) + (val x y c18) * circulation F (site0 x y) (site2 x y) (site5 x y)) +
      ((0) * circulation F (site6 x y) (site2 x y) (site5 x y) + (-val x y c23) * circulation F (site0 x y) (site4 x y) (site5 x y)) +
      ((val x y c31) * circulation F (site2 x y) (site4 x y) (site5 x y) + (0) * circulation F (site0 x y) (site6 x y) (site5 x y)))) =
     val x y denom * boundary F (site0 x y) (site1 x y) (site2 x y) (site3 x y) (site4 x y)
  simp only [zero_mul,zero_add,add_zero,circulation,boundary]
  rw [hf.1 (site0 x y) (site1 x y),
    hf.1 (site0 x y) (site2 x y),
    hf.1 (site0 x y) (site3 x y),
    hf.1 (site0 x y) (site4 x y),
    hf.1 (site0 x y) (site5 x y),
    hf.1 (site0 x y) (site6 x y),
    hf.1 (site1 x y) (site2 x y),
    hf.1 (site1 x y) (site4 x y),
    hf.1 (site1 x y) (site5 x y),
    hf.1 (site1 x y) (site6 x y),
    hf.1 (site2 x y) (site3 x y),
    hf.1 (site2 x y) (site5 x y),
    hf.1 (site2 x y) (site6 x y),
    hf.1 (site3 x y) (site4 x y),
    hf.1 (site3 x y) (site6 x y),
    hf.1 (site4 x y) (site5 x y)]
  have e01 := edge01 x y
  simp only [plus_apply,minus_apply] at e01
  have e02 := edge02 x y
  simp only [plus_apply,minus_apply] at e02
  have e03 := edge03 x y
  simp only [plus_apply,minus_apply] at e03
  have e04 := edge04 x y
  simp only [plus_apply,minus_apply] at e04
  have e05 := edge05 x y
  simp only [plus_apply,minus_apply] at e05
  have e06 := edge06 x y
  simp only [plus_apply,minus_apply] at e06
  have e12 := edge12 x y
  simp only [plus_apply,minus_apply] at e12
  have e14 := edge14 x y
  simp only [plus_apply,minus_apply] at e14
  have e15 := edge15 x y
  simp only [plus_apply,minus_apply] at e15
  have e16 := edge16 x y
  simp only [plus_apply,minus_apply] at e16
  have e23 := edge23 x y
  simp only [plus_apply,minus_apply] at e23
  have e24 := edge24 x y
  simp only [plus_apply,minus_apply] at e24
  have e25 := edge25 x y
  simp only [plus_apply,minus_apply] at e25
  have e26 := edge26 x y
  simp only [plus_apply,minus_apply] at e26
  have e34 := edge34 x y
  simp only [plus_apply,minus_apply] at e34
  have e35 := edge35 x y
  simp only [plus_apply,minus_apply] at e35
  have e36 := edge36 x y
  simp only [plus_apply,minus_apply] at e36
  have e45 := edge45 x y
  simp only [plus_apply,minus_apply] at e45
  have e46 := edge46 x y
  simp only [plus_apply,minus_apply] at e46
  linear_combination
    (F (site0 x y) (site1 x y)) * e01 +
    (F (site0 x y) (site2 x y)) * e02 +
    (F (site0 x y) (site3 x y)) * e03 +
    (F (site0 x y) (site4 x y)) * e04 +
    (F (site0 x y) (site5 x y)) * e05 +
    (F (site0 x y) (site6 x y)) * e06 +
    (F (site1 x y) (site2 x y)) * e12 +
    (F (site1 x y) (site4 x y)) * e14 +
    (F (site1 x y) (site5 x y)) * e15 +
    (F (site1 x y) (site6 x y)) * e16 +
    (F (site2 x y) (site3 x y)) * e23 +
    (F (site2 x y) (site4 x y)) * e24 +
    (F (site2 x y) (site5 x y)) * e25 +
    (F (site2 x y) (site6 x y)) * e26 +
    (F (site3 x y) (site4 x y)) * e34 +
    (F (site3 x y) (site5 x y)) * e35 +
    (F (site3 x y) (site6 x y)) * e36 +
    (F (site4 x y) (site5 x y)) * e45 +
    (F (site4 x y) (site6 x y)) * e46

end PentMix.Table.Param.Skew
