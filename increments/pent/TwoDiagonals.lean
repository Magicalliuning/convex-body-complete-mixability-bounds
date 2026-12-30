import DiagonalPrice

/-! Any convex pentagon admits two disjoint vertex pairs whose
three-copy residuals are both strictly inside. Their chords cross. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Diagonal

variable {P : Set E} {a b c d e : E}

def safe (a b c d e : E) : Prop :=
  det a d e * det c d e < det a b c * det b d e

theorem inside (hp : IsPentagon P) (h : Cycle P a b c d e) (k : safe a b c d e) :
    third P a c ∈ interior P := by
  have h₀ : third P a c ∈ P := (good_iff hp h).mp (le_of_lt k)
  have h₁ : 0 < det d e (third P a c) := by
    apply pos_of_mul_pos_right _ h.twice_pos.le
    rw [opposite hp h]
    exact sub_pos.mpr k
  by_contra hh
  have hw : Rim.ordered P ![a,b,c,d,e] := h
  obtain ⟨i,hi⟩ := Rim.tight hp hw (show third P a c ∈ frontier P from ⟨subset_closure h₀,hh⟩)
  fin_cases i
  · exact (first hp h).ne' hi
  · exact (second hp h).ne' hi
  · exact (next_side hp h).ne' hi
  · exact h₁.ne' hi
  · exact (last hp h).ne' hi

lemma upper (h : Cycle P a b c d e) :
    det a d e < det b d e ∨ det c d e < det b d e := by
  have hh := plucker b a c d e
  rw [det_swap a b c,det_swap a b e,det_swap a b d] at hh
  by_contra! hn
  have h₁ : det a b d ≤ det a b e := by linarith only [split a b d e,hn.1]
  have h₂ : det b c e ≤ det b c d := by linarith only [split b c d e,hn.2]
  have h₃ := mul_le_mul h₁ h₂ h.bce.le h.abe.le
  linarith only [h₃,hh,mul_pos h.abc h.bde]

lemma three_choices (h : Cycle P a b c d e) :
    safe a b c d e ∨ safe c d e a b ∨ safe d e a b c := by
  unfold safe
  rw [← det_next c a b,← det_next e a b,← det_next d a b,
    ← det_next d b c,det_next a d e,← det_next e b c]
  rcases upper h with h₁|h₂
  · rcases le_or_gt (det c d e) (det a b c) with hv|hv
    · left
      rw [mul_comm (det a b c)]
      exact (mul_lt_mul_of_pos_right h₁ h.cde).trans_le (mul_le_mul_of_nonneg_left hv h.bde.le)
    right;left
    have hx : det a b e < det a b d := by linarith only [split a b d e,h₁]
    exact (mul_lt_mul_of_pos_right hv h.abe).trans (mul_lt_mul_of_pos_left hx h.cde)
  rcases le_or_gt (det a d e) (det a b c) with hv|hv
  · left
    exact (mul_lt_mul_of_pos_left h₂ h.ade).trans_le (mul_le_mul_of_nonneg_right hv h.bde.le)
  right;right
  have hx : det b c d < det b c e := by linarith only [split b c d e,h₂]
  rw [mul_comm (det b c d)]
  exact (mul_lt_mul_of_pos_right hv h.bcd).trans (mul_lt_mul_of_pos_left hx h.ade)

lemma neighbors (A B C D E : Prop) (h₀ : A ∨ C ∨ D) (h₁ : B ∨ D ∨ E)
    (h₂ : C ∨ E ∨ A) (h₃ : D ∨ A ∨ B) (h₄ : E ∨ B ∨ C) :
    (A ∧ B) ∨ (B ∧ C) ∨ (C ∧ D) ∨ (D ∧ E) ∨ (E ∧ A) := by
  tauto

theorem choose_pair (hp : IsPentagon P) :
    ∃ a b c d e, Cycle P a b c d e ∧ safe a b c d e ∧ safe b c d e a := by
  obtain ⟨a,b,c,d,e,h⟩ := exists_cycle hp
  rcases neighbors _ _ _ _ _ (three_choices h) (three_choices h.next)
      (three_choices h.next.next) (three_choices h.next.next.next)
      (three_choices h.next.next.next.next) with k|k|k|k|k
  · exact ⟨a,b,c,d,e,h,k⟩
  · exact ⟨b,c,d,e,a,h.next,k⟩
  · exact ⟨c,d,e,a,b,h.next.next,k⟩
  · exact ⟨d,e,a,b,c,h.next.next.next,k⟩
  · exact ⟨e,a,b,c,d,h.next.next.next.next,k⟩

theorem two_diagonals (hp : IsPentagon P) :
    ∃ a b c d e, Cycle P a b c d e ∧
      ∃ x ∈ interior P, ∃ y ∈ interior P,
      a+c+x = (3:ℕ) • centroid P ∧ b+d+y = (3:ℕ) • centroid P := by
  obtain ⟨a,b,c,d,e,h,hi,hj⟩ := choose_pair hp
  exact ⟨a,b,c,d,e,h,_,inside hp h hi,_,inside hp h.next hj,third_eq _ _ _,third_eq _ _ _⟩

end PentMix.Table.Diagonal
