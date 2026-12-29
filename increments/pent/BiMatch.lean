import BiGeometry
import BiRows

/- Match the two arrays of signed coefficients to actual determinants. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Skew
open Normalize Bi Data Twin

lemma match0 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Matches ![site1 x y,site3 x y,site5 x y] (site0 x y) ![site0 x y,site2 x y,site4 x y,site6 x y] (base0 x y) (ray0 x y)
      (amtB0 x y) (amtR0 x y) := by
  refine ⟨?_,?_,allocate0 hx hy⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact mul_zero _
    · change det (site5 x y) (site1 x y) (site0 x y) * (-val x y c8) = val x y w8
      rw [area8,neg_mul_neg,mass8]
    · exact mul_zero _
    · change det (site3 x y) (site5 x y) (site2 x y) * (val x y c3) = val x y w3
      rw [area3,mass3]
    · change det (site5 x y) (site1 x y) (site2 x y) * (val x y c9) = val x y w9
      rw [area9,mass9]
    · exact mul_zero _
    · change det (site3 x y) (site5 x y) (site4 x y) * (-val x y c4) = val x y w4
      rw [area4,neg_mul_neg,mass4]
    · exact mul_zero _
    · exact mul_zero _
    · exact mul_zero _
    · exact mul_zero _
    · exact mul_zero _
  · intro i j
    fin_cases i <;> fin_cases j
    · exact mul_zero _
    · exact mul_zero _
    · exact mul_zero _
    · change det (site0 x y) (site1 x y) (site2 x y) * (val x y c0) = val x y w0
      rw [area0,mass0]
    · exact mul_zero _
    · exact mul_zero _
    · exact mul_zero _
    · change det (site0 x y) (site3 x y) (site4 x y) * (val x y c6) = val x y w6
      rw [area6,mass6]
    · exact mul_zero _
    · change det (site0 x y) (site1 x y) (site6 x y) * (val x y c2) = val x y w2
      rw [area2,mass2]
    · change det (site0 x y) (site3 x y) (site6 x y) * (-val x y c7) = val x y w7
      rw [area7,neg_mul_neg,mass7]
    · exact mul_zero _
lemma match1 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Matches ![site2 x y,site4 x y,site6 x y] (site0 x y) ![site0 x y,site1 x y,site3 x y,site5 x y] (base1 x y) (ray1 x y)
      (amtB1 x y) (amtR1 x y) := by
  refine ⟨?_,?_,allocate1 hx hy⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · change det (site4 x y) (site6 x y) (site0 x y) * (-val x y c19) = val x y w19
      rw [area19,neg_mul_neg,mass19]
    · exact mul_zero _
    · change det (site2 x y) (site4 x y) (site0 x y) * (val x y c28) = val x y w28
      rw [area28,mass28]
    · exact mul_zero _
    · change det (site6 x y) (site2 x y) (site1 x y) * (-val x y c24) = val x y w24
      rw [area24,neg_mul_neg,mass24]
    · change det (site2 x y) (site4 x y) (site1 x y) * (val x y c29) = val x y w29
      rw [area29,mass29]
    · change det (site4 x y) (site6 x y) (site3 x y) * (val x y c20) = val x y w20
      rw [area20,mass20]
    · change det (site6 x y) (site2 x y) (site3 x y) * (val x y c25) = val x y w25
      rw [area25,mass25]
    · change det (site2 x y) (site4 x y) (site3 x y) * (-val x y c30) = val x y w30
      rw [area30,neg_mul_neg,mass30]
    · exact mul_zero _
    · exact mul_zero _
    · change det (site2 x y) (site4 x y) (site5 x y) * (val x y c31) = val x y w31
      rw [area31,mass31]
  · intro i j
    fin_cases i <;> fin_cases j
    · exact mul_zero _
    · exact mul_zero _
    · exact mul_zero _
    · change det (site0 x y) (site2 x y) (site1 x y) * (-val x y c16) = val x y w16
      rw [area16,neg_mul_neg,mass16]
    · change det (site0 x y) (site4 x y) (site1 x y) * (-val x y c21) = val x y w21
      rw [area21,neg_mul_neg,mass21]
    · change det (site0 x y) (site6 x y) (site1 x y) * (-val x y c26) = val x y w26
      rw [area26,neg_mul_neg,mass26]
    · exact mul_zero _
    · change det (site0 x y) (site4 x y) (site3 x y) * (-val x y c22) = val x y w22
      rw [area22,neg_mul_neg,mass22]
    · change det (site0 x y) (site6 x y) (site3 x y) * (val x y c27) = val x y w27
      rw [area27,mass27]
    · change det (site0 x y) (site2 x y) (site5 x y) * (val x y c18) = val x y w18
      rw [area18,mass18]
    · change det (site0 x y) (site4 x y) (site5 x y) * (-val x y c23) = val x y w23
      rw [area23,neg_mul_neg,mass23]
    · exact mul_zero _

end PentMix.Table.Param.Skew
