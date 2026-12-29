import BiIdentity
import BevelCuts

/- Four complete copies for a square cut at arbitrary positive fractions
on two adjacent sides, and for every invertible affine image. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Skew
open Normalize Twin
variable {p q x y : ℝ} {P : Set E} {a b c d e : E}

theorem positive_quadrant (hx : 0 < x) (hy : 0 < y) : Published (body x y) 4 := by
  have h := dimensions hx hy
  have k : Cycle (body x y) (site0 x y) (site1 x y) (site2 x y) (site3 x y) (site4 x y) :=
    h.order.cycle
  have h₁ := mkFrame (show IsPentagon (body x y) from h.pent)
    k.mem k.next.mem k.next.next.next.mem (mem5 hx hy) (z:=common x y) rfl
  have h₂ := mkFrame (show IsPentagon (body x y) from h.pent)
    k.mem k.next.next.mem k.next.next.next.next.mem (mem6 hx hy) (equal_sums x y)
  exact balanced_law k h₁ h₂ (match0 hx hy) (match1 hx hy)
    (Data.positive_den hx hy) (identity x y)

lemma lower_side (hq : 0 < q) (hk : q < p) (hp : p < 1) : Published (beveled 1 p q) 4 := by
  let x := (p-q)/(1-p)
  let y := q/(1-p)
  have hd := sub_pos.mpr hp
  have hx : 0 < x := div_pos (sub_pos.mpr hk) hd
  have hy : 0 < y := div_pos hq hd
  have H := dimensions hx hy
  have ht := scaled H (positive_quadrant hx hy)
  have hf : 0 < 1+x+y := by positivity
  have he : p*(1+x+y) = x+y := by unfold x y;field_simp;ring
  have he' : q*(1+x+y) = y := by unfold x y;field_simp;ring
  have h₁ : cutP x y/side x y = p := by
    rw [div_eq_iff H.r0.ne']
    apply mul_right_cancel₀ hf.ne'
    rw [(factors x y).1,← he]
    ring
  have h₂ : cutQ x y/side x y = q := by
    rw [div_eq_iff H.r0.ne']
    apply mul_right_cancel₀ hf.ne'
    rw [(factors x y).2]
    linear_combination -(side x y)*he'
  rwa [h₁,h₂] at ht

theorem all_cuts (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) :
    Published (beveled 1 p q) 4 := by
  rcases lt_trichotomy q p with h|h|h
  · exact lower_side hq.1 h hp.2
  · subst q
    exact four_range hp.1 hp.2
  exact exchange (lower_side hp.1 h hq.2)

theorem affine_four (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (o r s : E) (hd : det 0 r s ≠ 0) :
    Published (hull5 o (o+r) (o+r+p • s) (o+q • r+s) (o+s)) 4 := by
  have h := push (all_cuts hp hq) hd o
  unfold beveled O B C D E₀ at h
  rw [frame_hull5] at h
  simp only [frame_xy,zero_smul,one_smul,add_zero] at h
  exact h

def Pairs (a b c d e : E) :=
  det 0 (b-a) (d-e) = 0 ∧ det 0 (e-a) (c-b) = 0

lemma recover (h : Cycle P a b c d e) (hs : Pairs a b c d e) :
    ∃ p ∈ Ioo (0:ℝ) 1, ∃ q ∈ Ioo (0:ℝ) 1,
      c = a+(b-a)+p • (e-a) ∧ d = a+q • (b-a)+(e-a) := by
  obtain ⟨hl,hr⟩ := hs
  simp only [det,PiLp.zero_apply,PiLp.sub_apply] at hl hr
  have hc : det a c e = det a b e := by unfold det;linarith only [hr]
  have hd : det a b d = det a b e := by unfold det;linarith only [hl]
  let p := det a b c / det a b e
  let q := det a d e / det a b e
  have hp : 0 < p := div_pos h.abc h.abe
  have hq : 0 < q := div_pos h.ade h.abe
  have h₁ : c = a+(b-a)+p • (e-a) := by
    have hx := Skip.basis_identity h.abe.ne' c
    rw [hc,div_self h.abe.ne',frame_xy,one_smul] at hx
    exact hx.symm
  have h₂ : d = a+q • (b-a)+(e-a) := by
    have hx := Skip.basis_identity h.abe.ne' d
    rw [hd,div_self h.abe.ne',frame_xy,one_smul] at hx
    exact hx.symm
  have h₃ : det b c d = (p*det a b e)*(1-q) := by
    rw [h₁,h₂]
    simp only [det,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    ring
  have h₄ : det c d e = (q*det a b e)*(1-p) := by
    rw [h₁,h₂]
    simp only [det,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    ring
  have ht := h.bcd
  have hu := h.cde
  rw [h₃] at ht
  rw [h₄] at hu
  exact ⟨p,⟨hp,sub_pos.mp (pos_of_mul_pos_right hu (mul_pos hq h.abe).le)⟩,
    q,⟨hq,sub_pos.mp (pos_of_mul_pos_right ht (mul_pos hp h.abe).le)⟩,h₁,h₂⟩

theorem parallel_four (hp : IsPentagon P) (h : Cycle P a b c d e)
    (hs : Pairs a b c d e) :
    OMA.S_finance_convex_body_complete_mixability.CompletelyMixable 4
      (OMA.S_finance_convex_body_complete_mixability.uniformOn P) := by
  obtain ⟨p,hp₀,q,hq₀,hc,hd⟩ := recover h hs
  have hr : det 0 (b-a) (e-a) ≠ 0 := by rw [Slide.chart_det];exact h.abe.ne'
  have he := affine_four hp₀ hq₀ a (b-a) (e-a) hr
  rw [← hc,← hd,show a+(b-a)=b by abel,show a+(e-a)=e by abel,hull5,← h.vertices,hp.hull] at he
  exact he

theorem remaining_counts (hp : IsPentagon P) (h : Cycle P a b c d e)
    (hs : Pairs a b c d e) :
    (∀ n : ℕ, 3 ≤ n → Published P n) ↔ Published P 3 ∧ Published P 5 := by
  simp_rw [published_iff hp,mix_all_iff]
  exact ⟨fun k => ⟨k.1,k.2.2⟩,fun k =>
    ⟨k.1,(published_iff hp _).mp (parallel_four hp h hs),k.2⟩⟩

end PentMix.Table.Param.Skew
