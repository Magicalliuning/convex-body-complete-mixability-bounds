import BivariateData
import TwinBalance

/- The two directions of assignment. In each, the four amounts at
the receiving points agree. Each complementary pair has equal totals
and its demand at a single label does not exceed that total. -/
noncomputable section
namespace PentMix.Table.Param.Skew
open Bi Data Twin


def base0 (x y : ℝ) : Costs :=
  ![
    ![0,-val x y c8,0],
    ![val x y c3,val x y c9,0],
    ![-val x y c4,0,0],
    ![0,0,0]]

def ray0 (x y : ℝ) : Costs :=
  ![
    ![0,0,0],
    ![val x y c0,0,0],
    ![0,val x y c6,0],
    ![val x y c2,-val x y c7,0]]

def amtB0 (x y : ℝ) : Costs :=
  ![
    ![val x y nilP,val x y w8,val x y nilP],
    ![val x y w3,val x y w9,val x y nilP],
    ![val x y w4,val x y nilP,val x y nilP],
    ![val x y nilP,val x y nilP,val x y nilP]]

def amtR0 (x y : ℝ) : Costs :=
  ![
    ![val x y nilP,val x y nilP,val x y nilP],
    ![val x y w0,val x y nilP,val x y nilP],
    ![val x y nilP,val x y w6,val x y nilP],
    ![val x y w2,val x y w7,val x y nilP]]

set_option maxHeartbeats 3600000 in
theorem allocate0 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ t, WeightOK (amtB0 x y) (amtR0 x y) t := by
  refine ⟨∑ j, (amtB0 x y 0 j + amtR0 x y 0 j),?_,?_⟩
  · intro i
    fin_cases i
    · rfl
    · rw [Fin.sum_univ_three,Fin.sum_univ_three]
      change val x y w3 + val x y w0 + (val x y w9 + val x y nilP) + (val x y nilP + val x y nilP) =
        val x y nilP + val x y nilP + (val x y w8 + val x y nilP) + (val x y nilP + val x y nilP)
      have he := verified (plus (plus w3 (plus w0 w9)) (plus nilP (plus nilP nilP))) (plus (plus nilP (plus nilP w8)) (plus nilP (plus nilP nilP))) (by decide +kernel) x y
      simp only [plus_apply] at he
      linear_combination he
    · rw [Fin.sum_univ_three,Fin.sum_univ_three]
      change val x y w4 + val x y nilP + (val x y nilP + val x y w6) + (val x y nilP + val x y nilP) =
        val x y nilP + val x y nilP + (val x y w8 + val x y nilP) + (val x y nilP + val x y nilP)
      have he := verified (plus (plus w4 (plus nilP nilP)) (plus w6 (plus nilP nilP))) (plus (plus nilP (plus nilP w8)) (plus nilP (plus nilP nilP))) (by decide +kernel) x y
      simp only [plus_apply] at he
      linear_combination he
    · rw [Fin.sum_univ_three,Fin.sum_univ_three]
      change val x y nilP + val x y w2 + (val x y nilP + val x y w7) + (val x y nilP + val x y nilP) =
        val x y nilP + val x y nilP + (val x y w8 + val x y nilP) + (val x y nilP + val x y nilP)
      have he := verified (plus (plus nilP (plus w2 nilP)) (plus w7 (plus nilP nilP))) (plus (plus nilP (plus nilP w8)) (plus nilP (plus nilP nilP))) (by decide +kernel) x y
      simp only [plus_apply] at he
      linear_combination he
  intro j
  fin_cases j
  · refine ⟨?_,?_,?_,?_⟩
    · intro i
      fin_cases i
      · exact le_rfl
      · exact nn3 hx.le hy.le
      · exact nn4 hx.le hy.le
      · exact le_rfl
    · intro i
      fin_cases i
      · exact le_rfl
      · exact nn0 hx.le hy.le
      · exact le_rfl
      · exact nn2 hx.le hy.le
    · rw [Fin.sum_univ_four,Fin.sum_univ_four]
      change val x y nilP + val x y w3 + val x y w4 + val x y nilP = val x y nilP + val x y w0 + val x y nilP + val x y w2
      have he := verified (plus (plus nilP w3) (plus w4 nilP)) (plus (plus nilP w0) (plus nilP w2)) (by decide +kernel) x y
      simp only [plus_apply] at he
      linear_combination he
    intro i
    rw [Fin.sum_univ_four]
    fin_cases i
    · change val x y nilP + val x y nilP ≤ val x y nilP + val x y w3 + val x y w4 + val x y nilP
      have he := Bi.le (plus nilP nilP) (plus (plus nilP w3) (plus w4 nilP)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
    · change val x y w3 + val x y w0 ≤ val x y nilP + val x y w3 + val x y w4 + val x y nilP
      have he := Bi.le (plus w3 w0) (plus (plus nilP w3) (plus w4 nilP)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
    · change val x y w4 + val x y nilP ≤ val x y nilP + val x y w3 + val x y w4 + val x y nilP
      have he := Bi.le (plus w4 nilP) (plus (plus nilP w3) (plus w4 nilP)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
    · change val x y nilP + val x y w2 ≤ val x y nilP + val x y w3 + val x y w4 + val x y nilP
      have he := Bi.le (plus nilP w2) (plus (plus nilP w3) (plus w4 nilP)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
  · refine ⟨?_,?_,?_,?_⟩
    · intro i
      fin_cases i
      · exact nn8 hx.le hy.le
      · exact nn9 hx.le hy.le
      · exact le_rfl
      · exact le_rfl
    · intro i
      fin_cases i
      · exact le_rfl
      · exact le_rfl
      · exact nn6 hx.le hy.le
      · exact nn7 hx.le hy.le
    · rw [Fin.sum_univ_four,Fin.sum_univ_four]
      change val x y w8 + val x y w9 + val x y nilP + val x y nilP = val x y nilP + val x y nilP + val x y w6 + val x y w7
      have he := verified (plus (plus w8 w9) (plus nilP nilP)) (plus (plus nilP nilP) (plus w6 w7)) (by decide +kernel) x y
      simp only [plus_apply] at he
      linear_combination he
    intro i
    rw [Fin.sum_univ_four]
    fin_cases i
    · change val x y w8 + val x y nilP ≤ val x y w8 + val x y w9 + val x y nilP + val x y nilP
      have he := Bi.le (plus w8 nilP) (plus (plus w8 w9) (plus nilP nilP)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
    · change val x y w9 + val x y nilP ≤ val x y w8 + val x y w9 + val x y nilP + val x y nilP
      have he := Bi.le (plus w9 nilP) (plus (plus w8 w9) (plus nilP nilP)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
    · change val x y nilP + val x y w6 ≤ val x y w8 + val x y w9 + val x y nilP + val x y nilP
      have he := Bi.le (plus nilP w6) (plus (plus w8 w9) (plus nilP nilP)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
    · change val x y nilP + val x y w7 ≤ val x y w8 + val x y w9 + val x y nilP + val x y nilP
      have he := Bi.le (plus nilP w7) (plus (plus w8 w9) (plus nilP nilP)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
  · refine ⟨?_,?_,?_,?_⟩
    · intro i
      fin_cases i
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl
    · intro i
      fin_cases i
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl
    · rfl
    intro i
    rw [Fin.sum_univ_four]
    fin_cases i
    · change val x y nilP + val x y nilP ≤ val x y nilP + val x y nilP + val x y nilP + val x y nilP
      have he := Bi.le (plus nilP nilP) (plus (plus nilP nilP) (plus nilP nilP)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
    · change val x y nilP + val x y nilP ≤ val x y nilP + val x y nilP + val x y nilP + val x y nilP
      have he := Bi.le (plus nilP nilP) (plus (plus nilP nilP) (plus nilP nilP)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
    · change val x y nilP + val x y nilP ≤ val x y nilP + val x y nilP + val x y nilP + val x y nilP
      have he := Bi.le (plus nilP nilP) (plus (plus nilP nilP) (plus nilP nilP)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
    · change val x y nilP + val x y nilP ≤ val x y nilP + val x y nilP + val x y nilP + val x y nilP
      have he := Bi.le (plus nilP nilP) (plus (plus nilP nilP) (plus nilP nilP)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he

def base1 (x y : ℝ) : Costs :=
  ![
    ![-val x y c19,0,val x y c28],
    ![0,-val x y c24,val x y c29],
    ![val x y c20,val x y c25,-val x y c30],
    ![0,0,val x y c31]]

def ray1 (x y : ℝ) : Costs :=
  ![
    ![0,0,0],
    ![-val x y c16,-val x y c21,-val x y c26],
    ![0,-val x y c22,val x y c27],
    ![val x y c18,-val x y c23,0]]

def amtB1 (x y : ℝ) : Costs :=
  ![
    ![val x y w19,val x y nilP,val x y w28],
    ![val x y nilP,val x y w24,val x y w29],
    ![val x y w20,val x y w25,val x y w30],
    ![val x y nilP,val x y nilP,val x y w31]]

def amtR1 (x y : ℝ) : Costs :=
  ![
    ![val x y nilP,val x y nilP,val x y nilP],
    ![val x y w16,val x y w21,val x y w26],
    ![val x y nilP,val x y w22,val x y w27],
    ![val x y w18,val x y w23,val x y nilP]]

set_option maxHeartbeats 3600000 in
theorem allocate1 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ t, WeightOK (amtB1 x y) (amtR1 x y) t := by
  refine ⟨∑ j, (amtB1 x y 0 j + amtR1 x y 0 j),?_,?_⟩
  · intro i
    fin_cases i
    · rfl
    · rw [Fin.sum_univ_three,Fin.sum_univ_three]
      change val x y nilP + val x y w16 + (val x y w24 + val x y w21) + (val x y w29 + val x y w26) =
        val x y w19 + val x y nilP + (val x y nilP + val x y nilP) + (val x y w28 + val x y nilP)
      have he := verified (plus (plus nilP (plus w16 w24)) (plus w21 (plus w29 w26))) (plus (plus w19 (plus nilP nilP)) (plus nilP (plus w28 nilP))) (by decide +kernel) x y
      simp only [plus_apply] at he
      linear_combination he
    · rw [Fin.sum_univ_three,Fin.sum_univ_three]
      change val x y w20 + val x y nilP + (val x y w25 + val x y w22) + (val x y w30 + val x y w27) =
        val x y w19 + val x y nilP + (val x y nilP + val x y nilP) + (val x y w28 + val x y nilP)
      have he := verified (plus (plus w20 (plus nilP w25)) (plus w22 (plus w30 w27))) (plus (plus w19 (plus nilP nilP)) (plus nilP (plus w28 nilP))) (by decide +kernel) x y
      simp only [plus_apply] at he
      linear_combination he
    · rw [Fin.sum_univ_three,Fin.sum_univ_three]
      change val x y nilP + val x y w18 + (val x y nilP + val x y w23) + (val x y w31 + val x y nilP) =
        val x y w19 + val x y nilP + (val x y nilP + val x y nilP) + (val x y w28 + val x y nilP)
      have he := verified (plus (plus nilP (plus w18 nilP)) (plus w23 (plus w31 nilP))) (plus (plus w19 (plus nilP nilP)) (plus nilP (plus w28 nilP))) (by decide +kernel) x y
      simp only [plus_apply] at he
      linear_combination he
  intro j
  fin_cases j
  · refine ⟨?_,?_,?_,?_⟩
    · intro i
      fin_cases i
      · exact nn19 hx.le hy.le
      · exact le_rfl
      · exact nn20 hx.le hy.le
      · exact le_rfl
    · intro i
      fin_cases i
      · exact le_rfl
      · exact nn16 hx.le hy.le
      · exact le_rfl
      · exact nn18 hx.le hy.le
    · rw [Fin.sum_univ_four,Fin.sum_univ_four]
      change val x y w19 + val x y nilP + val x y w20 + val x y nilP = val x y nilP + val x y w16 + val x y nilP + val x y w18
      have he := verified (plus (plus w19 nilP) (plus w20 nilP)) (plus (plus nilP w16) (plus nilP w18)) (by decide +kernel) x y
      simp only [plus_apply] at he
      linear_combination he
    intro i
    rw [Fin.sum_univ_four]
    fin_cases i
    · change val x y w19 + val x y nilP ≤ val x y w19 + val x y nilP + val x y w20 + val x y nilP
      have he := Bi.le (plus w19 nilP) (plus (plus w19 nilP) (plus w20 nilP)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
    · change val x y nilP + val x y w16 ≤ val x y w19 + val x y nilP + val x y w20 + val x y nilP
      have he := Bi.le (plus nilP w16) (plus (plus w19 nilP) (plus w20 nilP)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
    · change val x y w20 + val x y nilP ≤ val x y w19 + val x y nilP + val x y w20 + val x y nilP
      have he := Bi.le (plus w20 nilP) (plus (plus w19 nilP) (plus w20 nilP)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
    · change val x y nilP + val x y w18 ≤ val x y w19 + val x y nilP + val x y w20 + val x y nilP
      have he := Bi.le (plus nilP w18) (plus (plus w19 nilP) (plus w20 nilP)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
  · refine ⟨?_,?_,?_,?_⟩
    · intro i
      fin_cases i
      · exact le_rfl
      · exact nn24 hx.le hy.le
      · exact nn25 hx.le hy.le
      · exact le_rfl
    · intro i
      fin_cases i
      · exact le_rfl
      · exact nn21 hx.le hy.le
      · exact nn22 hx.le hy.le
      · exact nn23 hx.le hy.le
    · rw [Fin.sum_univ_four,Fin.sum_univ_four]
      change val x y nilP + val x y w24 + val x y w25 + val x y nilP = val x y nilP + val x y w21 + val x y w22 + val x y w23
      have he := verified (plus (plus nilP w24) (plus w25 nilP)) (plus (plus nilP w21) (plus w22 w23)) (by decide +kernel) x y
      simp only [plus_apply] at he
      linear_combination he
    intro i
    rw [Fin.sum_univ_four]
    fin_cases i
    · change val x y nilP + val x y nilP ≤ val x y nilP + val x y w24 + val x y w25 + val x y nilP
      have he := Bi.le (plus nilP nilP) (plus (plus nilP w24) (plus w25 nilP)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
    · change val x y w24 + val x y w21 ≤ val x y nilP + val x y w24 + val x y w25 + val x y nilP
      have he := Bi.le (plus w24 w21) (plus (plus nilP w24) (plus w25 nilP)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
    · change val x y w25 + val x y w22 ≤ val x y nilP + val x y w24 + val x y w25 + val x y nilP
      have he := Bi.le (plus w25 w22) (plus (plus nilP w24) (plus w25 nilP)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
    · change val x y nilP + val x y w23 ≤ val x y nilP + val x y w24 + val x y w25 + val x y nilP
      have he := Bi.le (plus nilP w23) (plus (plus nilP w24) (plus w25 nilP)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
  · refine ⟨?_,?_,?_,?_⟩
    · intro i
      fin_cases i
      · exact nn28 hx.le hy.le
      · exact nn29 hx.le hy.le
      · exact nn30 hx.le hy.le
      · exact nn31 hx.le hy.le
    · intro i
      fin_cases i
      · exact le_rfl
      · exact nn26 hx.le hy.le
      · exact nn27 hx.le hy.le
      · exact le_rfl
    · rw [Fin.sum_univ_four,Fin.sum_univ_four]
      change val x y w28 + val x y w29 + val x y w30 + val x y w31 = val x y nilP + val x y w26 + val x y w27 + val x y nilP
      have he := verified (plus (plus w28 w29) (plus w30 w31)) (plus (plus nilP w26) (plus w27 nilP)) (by decide +kernel) x y
      simp only [plus_apply] at he
      linear_combination he
    intro i
    rw [Fin.sum_univ_four]
    fin_cases i
    · change val x y w28 + val x y nilP ≤ val x y w28 + val x y w29 + val x y w30 + val x y w31
      have he := Bi.le (plus w28 nilP) (plus (plus w28 w29) (plus w30 w31)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
    · change val x y w29 + val x y w26 ≤ val x y w28 + val x y w29 + val x y w30 + val x y w31
      have he := Bi.le (plus w29 w26) (plus (plus w28 w29) (plus w30 w31)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
    · change val x y w30 + val x y w27 ≤ val x y w28 + val x y w29 + val x y w30 + val x y w31
      have he := Bi.le (plus w30 w27) (plus (plus w28 w29) (plus w30 w31)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he
    · change val x y w31 + val x y nilP ≤ val x y w28 + val x y w29 + val x y w30 + val x y w31
      have he := Bi.le (plus w31 nilP) (plus (plus w28 w29) (plus w30 w31)) (by decide +kernel) hx.le hy.le
      simp only [plus_apply] at he
      linear_combination he

end PentMix.Table.Param.Skew
