import OctShape

/-! Choose one of the two sums with three unassigned entries. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Eight

variable {P : Set E} {a b : E} {p q L R : ℝ}

def shift (L R d : ℝ) := R-L+(1+L-R)*d/2
def gain (L R : ℝ) := max 0 (13/20*|R-L|-(1-21/20*(L+R))/3)
def allowance (L R : ℝ) := 1/3-gain L R
def large (L R : ℝ) := (L+R+|R-L|)/2

lemma large_left (L R : ℝ) : L ≤ large L R := by
  unfold large
  linarith only [neg_le_abs (R-L)]

lemma large_right (L R : ℝ) : R ≤ large L R := by
  unfold large
  linarith only [le_abs_self (R-L)]

lemma gain_nn (L R : ℝ) : 0 ≤ gain L R := le_max_left _ _

namespace Band
variable (h : Band P a b p q L R)
include h

lemma spread : |R-L| ≤ L+R-2/3 := by
  rw [abs_le]
  constructor <;> linarith only [h.loL,h.loR]

lemma gain_le : gain L R ≤ L+R-2/3 := by
  have hb := h.bounds
  exact max_le (by linarith only [hb.1]) (by linarith only [hb.1,hb.2.1,h.spread])

lemma center_gap :
    let e := shift L R (height p q) - (aimL p + aimR p)/2
    gain L R ≤ |e| ∧ |e| ≤ 1/3 := by
  intro e
  have hl : 0 ≤ 939/1000*p - (dsum p q+1/20)*L := by
    unfold dsum
    linarith only [h.capL]
  have hr : 0 ≤ 939/1000*q - (dsum p q+1/20)*R := by
    unfold dsum
    linarith only [h.capR]
  have hw := mul_nonneg (show 0 ≤ 1-dsum p q by unfold dsum; linarith [h.hi])
    (show 0 ≤ 1-(L+R) by linarith [h.bounds.2.1])
  have hd : |e - 13/20*(R-L)| ≤ (1-21/20*(L+R))/3 := by
    unfold e shift height aimL aimR spanY
    unfold dsum at hl hr hw ⊢
    rw [abs_le]
    constructor <;> linarith only [hl,hr,hw]
  have hs := h.spread
  have hu := h.bounds.2.1
  have ha := abs_le.mp hd
  have hb := abs_le.mp hs
  constructor
  · apply max_le (abs_nonneg _)
    rcases le_total 0 (R-L) with he|he
    · rw [abs_of_nonneg he]
      linarith only [ha.1,le_abs_self e]
    · rw [abs_of_nonpos he]
      linarith only [ha.2,neg_le_abs e]
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hu]

theorem choice :
    ∃ s, (s = aimL p ∨ s = aimR p) ∧
      |s - shift L R (height p q)| ≤ allowance L R := by
  let e := shift L R (height p q) - (aimL p + aimR p)/2
  have he : gain L R ≤ |e| ∧ |e| ≤ 1/3 := h.center_gap
  have hd : aimR p - aimL p = 2/3 := by unfold aimR aimL; ring
  rcases le_total e 0 with h₁|h₁
  · refine ⟨aimL p,.inl rfl,?_⟩
    rw [abs_of_nonpos h₁] at he
    unfold e at he
    rw [allowance,abs_le]
    constructor <;> linarith only [he.1,he.2,hd]
  · refine ⟨aimR p,.inr rfl,?_⟩
    rw [abs_of_nonneg h₁] at he
    unfold e at he
    rw [allowance,abs_le]
    constructor <;> linarith only [he.1,he.2,hd]

end Band
end PentMix.Table.Eight
