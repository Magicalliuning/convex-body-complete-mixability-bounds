import PentagonCriterion

/-! Area-chain formula without any row nondegeneracy hypothesis.
A collapsed row has zero signed area and zero boundary. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table
variable {a b c : E} {F : E → E → ℝ}

lemma flat_parameter (hab : a ≠ b) (h : det a b c = 0) :
    ∃ t : ℝ, c = (1-t) • a + t • b := by
  by_cases hu : b 0 = a 0
  · have hv : b 1-a 1 ≠ 0 := by
      intro he
      apply hab
      ext i
      fin_cases i
      · exact hu.symm
      · exact (sub_eq_zero.mp he).symm
    refine ⟨(c 1-a 1)/(b 1-a 1),?_⟩
    ext i
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    field_simp
    unfold det at h
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> linarith only [h]
  · have hv := sub_ne_zero.mpr hu
    refine ⟨(c 0-a 0)/(b 0-a 0),?_⟩
    ext i
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    field_simp
    unfold det at h
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> linarith only [h]

lemma PathLaw.flat (hf : PathLaw F) (h : det a b c = 0) :
    F b c+F c a+F a b=0 := by
  by_cases hab : a=b
  · subst b
    linarith only [hf.1 a c,hf.1 a a]
  obtain ⟨t,ht⟩ := flat_parameter hab h
  rcases lt_or_ge t 0 with h0|h0
  · have hp : 0 < 1-t := by linarith
    have ha : a ∈ segment ℝ c b := by
      rw [segment_eq_image]
      refine ⟨1-1/(1-t),⟨sub_nonneg.mpr ((div_le_one hp).mpr (by linarith)),
        sub_le_self _ (by positivity)⟩,?_⟩
      rw [ht]
      ext i
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      field_simp
      ring
    linarith only [hf.2 _ _ _ ha,hf.1 b c]
  rcases le_or_gt t 1 with h1|h1
  · have hc : c ∈ segment ℝ a b := by
      rw [segment_eq_image]
      exact ⟨t,⟨h0,h1⟩,ht.symm⟩
    linarith only [hf.2 _ _ _ hc,hf.1 a c,hf.1 b c]
  · have hp : 0 < t := by linarith
    have hb : b ∈ segment ℝ a c := by
      rw [segment_eq_image]
      refine ⟨1/t,⟨by positivity,(div_le_one hp).mpr h1.le⟩,?_⟩
      rw [ht]
      ext i
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      field_simp
      ring
    linarith only [hf.2 _ _ _ hb,hf.1 a c]

def circulation (F : E → E → ℝ) (a b c : E) := F a b+F b c+F c a

theorem row_area {P : Set E} (hp : IsPentagon P) (f : C(E,ℝ))
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) :
    det a b c * (2 * tri f a b c) = circulation (edgeInt P f) a b c := by
  by_cases hd : det a b c = 0
  · rw [hd,zero_mul,circulation]
    linarith only [(edgeInt_law hp.1 f).flat hd]
  · have he := edgeInt_ratio hp f ha hb hc hd
    unfold ratio at he
    unfold circulation
    linarith only [(div_eq_iff hd).mp he]

end PentMix.Table
