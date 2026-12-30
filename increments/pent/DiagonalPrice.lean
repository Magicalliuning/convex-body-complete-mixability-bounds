import RimSides

/-! For a diagonal ac, test only the opposite side de. The other four
oriented distances of 3g-a-c are strictly positive. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Diagonal

variable {P : Set E} {a b c d e : E}

def third (P : Set E) (a c : E) := (3:ℕ) • centroid P - a - c
def good (a b c d e : E) : Prop :=
  det a d e * det c d e ≤ det a b c * det b d e

lemma plucker (x a b c d : E) :
    det x a b * det x c d + det x a d * det x b c = det x a c * det x b d := by
  unfold det
  ring

lemma split (a b c d : E) : det a b c + det a c d = det a b d + det b c d := by
  unfold det
  ring

lemma distance (hp : IsPentagon P) (h : Cycle P a b c d e) (x y : E) :
    twice a b c d e * det x y (third P a c) =
    det a b c * det x y b + (det a c d + det a d e)*det x y d +
      det a d e * (det x y e - det x y c) := by
  have hx := h.mean hp 0
  have hy := h.mean hp 1
  rw [third,← Nat.cast_smul_eq_nsmul ℝ]
  simp only [det,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat,twice] at hx hy ⊢
  linear_combination (x 1-y 1)*hx + (y 0-x 0)*hy

lemma first (hp : IsPentagon P) (h : Cycle P a b c d e) :
    0 < det a b (third P a c) := by
  apply pos_of_mul_pos_right _ h.twice_pos.le
  rw [distance hp h,show det a b b = 0 by simp [det]]
  have he : det a c d + det a d e = det a c e + det c d e := split a c d e
  have hh : det a b d * det c d e + (det a c d+det a d e)*det a b e > 0 :=
    add_pos (mul_pos h.abd h.cde) (mul_pos (add_pos h.acd h.ade) h.abe)
  have hq := plucker a b c d e
  linarith only [hh,hq,congrArg (fun t => det a b d*t) he]

lemma second (hp : IsPentagon P) (h : Cycle P a b c d e) :
    0 < det b c (third P a c) := by
  apply pos_of_mul_pos_right _ h.twice_pos.le
  rw [distance hp h,show det b c b = 0 by simp [det],show det b c c = 0 by simp [det],
    mul_zero,zero_add,sub_zero]
  exact add_pos (mul_pos (add_pos h.acd h.ade) h.bcd) (mul_pos h.ade h.bce)

lemma next_side (hp : IsPentagon P) (h : Cycle P a b c d e) :
    0 < det c d (third P a c) := by
  apply pos_of_mul_pos_right _ h.twice_pos.le
  rw [distance hp h,show det c d d = 0 by simp [det],show det c d c = 0 by simp [det],
    det_next b c d,mul_zero,add_zero,sub_zero]
  exact add_pos (mul_pos h.abc h.bcd) (mul_pos h.ade h.cde)

lemma last (hp : IsPentagon P) (h : Cycle P a b c d e) :
    0 < det e a (third P a c) := by
  apply pos_of_mul_pos_right _ h.twice_pos.le
  rw [distance hp h,show det e a e = 0 by simp [det],
    ← det_next e a b,← det_next e a d,← det_next e a c]
  have he := split a c d e
  have hh := add_pos (mul_pos h.abc h.abe) (mul_pos h.ade h.cde)
  linarith only [hh,congrArg (fun t => det a d e*t) he]

lemma opposite (hp : IsPentagon P) (h : Cycle P a b c d e) :
    twice a b c d e * det d e (third P a c) =
      det a b c * det b d e - det a d e * det c d e := by
  rw [distance hp h,show det d e e = 0 by simp [det],show det d e d = 0 by simp [det],
    det_next b d e,det_next c d e]
  ring

theorem good_iff (hp : IsPentagon P) (h : Cycle P a b c d e) :
    good a b c d e ↔ third P a c ∈ P := by
  have hw : 0 ≤ det d e (third P a c) ↔ good a b c d e := by
    rw [← mul_nonneg_iff_of_pos_left h.twice_pos,opposite hp h,sub_nonneg]
    rfl
  have hh : Rim.ordered P ![a,b,c,d,e] := h
  rw [← hw,Rim.sides_iff hp hh]
  constructor
  · intro hv i
    fin_cases i
    · exact (first hp h).le
    · exact (second hp h).le
    · exact (next_side hp h).le
    · exact hv
    · exact (last hp h).le
  exact fun hv => hv 3

lemma third_eq (P : Set E) (a c : E) : a + c + third P a c = (3:ℕ) • centroid P := by
  unfold third
  abel

end PentMix.Table.Diagonal
