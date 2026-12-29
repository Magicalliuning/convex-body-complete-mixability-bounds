import FanPoint

/- Move the tip in the direction of the chord to the two positions
where the first or last fan triangle has zero area. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Slide
open Pair
variable {a b c d e : E}

def Bound (a b c d e : E) :=
  Half (body a {b,c,d,e}) a (partner a b c d e) (twice a b c d e)

lemma flat_left (h : det a b c = 0) :
    det b c e * det a c d = (det b c e + det b e a) * det b c d := by
  have he : det b c e * det a c d = (det b c e + det b e a) * det b c d +
      det a b c * (det b d e - det b c e) := by unfold det; ring
  rwa [h,zero_mul,add_zero] at he

lemma flat_right (h : det a d e = 0) :
    det b d e * det a c d = (det b d e + det b e a) * det c d e := by
  have he : det b d e * det a c d = (det b d e + det b e a) * det c d e +
      det a d e * (det b c e - det b d e) := by unfold det; ring
  rwa [h,zero_mul,add_zero] at he

lemma left_positive (hf : Floor b c d e) (ha : 0 < det b e a)
    (h : det a b c = 0) (hp : 0 < det b c d) : 0 < det a c d := by
  apply pos_of_mul_pos_right _ hf.bce.le
  rw [flat_left h]
  exact mul_pos (add_pos hf.bce ha) hp

lemma right_positive (hf : Floor b c d e) (ha : 0 < det b e a)
    (h : det a d e = 0) (hp : 0 < det c d e) : 0 < det a c d := by
  apply pos_of_mul_pos_right _ hf.bde.le
  rw [flat_right h]
  exact mul_pos (add_pos hf.bde ha) hp

lemma choose (a b e : E) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v=1 ∧
      u • shift a b e (-l) + v • shift a b e r = a := by
  have h := add_pos hl hr
  refine ⟨r/(l+r),l/(l+r),(div_pos hr h).le,(div_pos hl h).le,?_,?_⟩
  · rw [← add_div,add_comm r l,div_self h.ne']
  ext i
  simp only [shift,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  field_simp
  ring

theorem step (hf : Floor b c d e) (ha : 0 < det b e a)
    (hl : 0 < det a b c) (hr : 0 < det a d e)
    (L : ∀ z, Panel z b c d e → det z b c = 0 → 0 < det z d e → Bound z b c d e)
    (R : ∀ z, Panel z b c d e → det z d e = 0 → 0 < det z b c → Bound z b c d e) :
    Bound a b c d e := by
  let l := det a b c / det b c e
  let r := det a d e / det b d e
  have pl : 0 < l := div_pos hl hf.bce
  have pr : 0 < r := div_pos hr hf.bde
  let a₀ := shift a b e (-l)
  let a₁ := shift a b e r
  have h₀ : 0 < det b e a₀ := by unfold a₀; rw [shift_h]; exact ha
  have h₁ : 0 < det b e a₁ := by unfold a₁; rw [shift_h]; exact ha
  have ll : det a₀ b c = 0 := by
    unfold a₀ l
    rw [shift_l,neg_mul,div_mul_cancel₀ _ hf.bce.ne',add_neg_cancel]
  have rr : det a₁ d e = 0 := by
    unfold a₁ r
    rw [shift_r,div_mul_cancel₀ _ hf.bde.ne',sub_self]
  have lr : 0 < det a₀ d e := by
    unfold a₀
    rw [shift_r,neg_mul,sub_neg_eq_add]
    exact add_pos hr (mul_pos pl hf.bde)
  have rl : 0 < det a₁ b c := by
    unfold a₁
    rw [shift_l]
    exact add_pos hl (mul_pos pr hf.bce)
  have p₀ : Panel a₀ b c d e := by
    refine ⟨hf,h₀,ll.ge,?_,lr.le⟩
    apply nonneg_of_mul_nonneg_right _ hf.bce
    rw [flat_left ll]
    exact mul_nonneg (add_pos hf.bce h₀).le hf.bcd
  have p₁ : Panel a₁ b c d e := by
    refine ⟨hf,h₁,rl.le,?_,rr.ge⟩
    apply nonneg_of_mul_nonneg_right _ hf.bde
    rw [flat_right rr]
    exact mul_nonneg (add_pos hf.bde h₁).le hf.cde
  obtain ⟨u,v,hu,hv,hw,he⟩ := choose a b e pl pr
  change u • a₀ + v • a₁ = a at he
  have f₀ : twice a₀ b c d e = twice a b c d e := shift_twice _ _ _ _ _ _
  have f₁ : twice a₁ b c d e = twice a b c d e := shift_twice _ _ _ _ _ _
  have hm := moving_lens p₀.roof p₁.roof (by simp)
    ((shift_h a b e (-l)).trans (shift_h a b e r).symm) p₀.mem p₁.mem
    ((shift_partner a b c d e (-l)).trans (shift_partner a b c d e r).symm) hu hv hw
  rw [partner_interp f₀ f₁ hw he,he] at hm
  have hL := L a₀ p₀ ll lr
  have hR := R a₁ p₁ rr rl
  unfold Bound Half at hL hR ⊢
  rw [f₀] at hL
  rw [f₁] at hR
  have H := add_le_add (mul_le_mul_of_nonneg_left hL hu) (mul_le_mul_of_nonneg_left hR hv)
  rw [← add_mul,hw,one_mul] at H
  linarith only [H,hm]

end PentMix.Table.Slide
