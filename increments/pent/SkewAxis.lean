import SkewFiveFast

noncomputable section
open Set
namespace PentMix.Table.Param.SkewAxis
open PentMix PentMix.Table Normalize

lemma seg_x {a b c : ℝ} (h₁ : a ≤ c) (h₂ : c ≤ b) :
    xy c 0 ∈ segment ℝ (xy a 0) (xy b 0) := by
  rcases (h₁.trans h₂).lt_or_eq with h | h
  · have hd := sub_pos.mpr h
    refine ⟨(b-c)/(b-a),(c-a)/(b-a),div_nonneg (sub_nonneg.mpr h₂) hd.le,
      div_nonneg (sub_nonneg.mpr h₁) hd.le,?_,?_⟩
    · rw [← add_div,show b-c+(c-a)=b-a by ring,div_self hd.ne']
    · ext l
      fin_cases l <;> simp [xy,PiLp.smul_apply,PiLp.add_apply]
      field_simp [hd.ne']
      ring
  · rw [show c=a by linarith]
    exact ⟨1,0,by norm_num,le_rfl,by ring,by simp⟩

lemma seg_y {a b c : ℝ} (h₁ : a ≤ c) (h₂ : c ≤ b) :
    xy 0 c ∈ segment ℝ (xy 0 a) (xy 0 b) := by
  rcases (h₁.trans h₂).lt_or_eq with h | h
  · have hd := sub_pos.mpr h
    refine ⟨(b-c)/(b-a),(c-a)/(b-a),div_nonneg (sub_nonneg.mpr h₂) hd.le,
      div_nonneg (sub_nonneg.mpr h₁) hd.le,?_,?_⟩
    · rw [← add_div,show b-c+(c-a)=b-a by ring,div_self hd.ne']
    · ext l
      fin_cases l <;> simp [xy,PiLp.smul_apply,PiLp.add_apply]
      field_simp [hd.ne']
      ring
  · rw [show c=a by linarith]
    exact ⟨1,0,by norm_num,le_rfl,by ring,by simp⟩

end PentMix.Table.Param.SkewAxis
