import RimGeometry

/- The two different boundary charts will use complementary heights.
   The determinant inequalities below separate points that might appear
   on both sheets. -/
noncomputable section
open Set MeasureTheory
namespace GaugePlane.Rim

variable {p : V → ℝ} {P : Polygon p} {a b c d : P.Face} {x y z v w : V} {r : ℝ}

theorem Frame.left_max (h : Frame P a b x r y z) (ho : 0 < cross x y)
    (he : x+v+w=0) (hv : p v = r) (hw : p w = r) :
    cross x v ≤ cross x y ∧ (cross x v = cross x y → v=y) := by
  have ha : a.val v ≤ a.val y := by rw [h.left,← hv]; exact P.below a _
  have hb : b.val y ≤ b.val v := by
    have hh := congrArg b.val he
    rw [map_add,map_add,map_zero] at hh
    rw [h.rev.az]
    linarith only [P.below b w,hh,hw]
  have h₁ := mul_le_mul_of_nonpos_left hb h.ax.2.le
  have h₂ := mul_le_mul_of_nonpos_left ha h.bx.2.le
  have hf : 0 < factor (a.val.prod b.val) := pos_of_mul_pos_left h.det ho.le
  constructor
  · apply le_of_mul_le_mul_left _ hf
    rw [← cross_linear,← cross_linear]
    exact sub_le_sub h₁ h₂
  · intro eq
    have hdet := congrArg (factor (a.val.prod b.val) * ·) eq
    rw [← cross_linear,← cross_linear] at hdet
    change a.val x * b.val v - b.val x * a.val v =
      a.val x * b.val y - b.val x * a.val y at hdet
    apply frame_inj h.det_ne
    apply Prod.ext
    · apply mul_left_cancel₀ h.bx.2.ne
      change b.val x * a.val v = b.val x * a.val y
      linarith only [hdet,h₁,h₂]
    · apply mul_left_cancel₀ h.ax.2.ne
      change a.val x * b.val v = a.val x * b.val y
      linarith only [hdet,h₁,h₂]

theorem Frame.back (h : Frame P a b x r y z) (he : v+y+w=0)
    (ha : a.val v = a.val x) (hw : p w ≤ r) :
    factor (a.val.prod b.val) * cross v y ≤ factor (a.val.prod b.val) * cross x y ∧
    (cross v y = cross x y → v=x) := by
  have hb : b.val x ≤ b.val v := by
    have hh := congrArg b.val he
    rw [map_add,map_add,map_zero,h.rev.az] at hh
    linarith only [P.below b w,hh,hw]
  rw [← cross_linear,← cross_linear]
  change a.val v * b.val y - b.val v * a.val y ≤ a.val x * b.val y - b.val x * a.val y ∧ _
  rw [ha,h.left]
  refine ⟨sub_le_sub_left (mul_le_mul_of_nonneg_right hb h.rpos.le) _,?_⟩
  intro e
  have hh := congrArg (factor (a.val.prod b.val) * ·) e
  rw [← cross_linear,← cross_linear] at hh
  change a.val v * b.val y - b.val v * a.val y = a.val x * b.val y - b.val x * a.val y at hh
  rw [ha,h.left] at hh
  exact frame_inj h.det_ne (Prod.ext ha (mul_right_cancel₀ h.rpos.ne' (sub_right_inj.mp hh)))

theorem Frame.back_strict (h : Frame P a b x r y z) (he : v+y+w=0)
    (ha : a.val v = a.val x) (hw : p w < r) :
    factor (a.val.prod b.val) * cross v y < factor (a.val.prod b.val) * cross x y := by
  have hb : b.val x < b.val v := by
    have hh := congrArg b.val he
    rw [map_add,map_add,map_zero,h.rev.az] at hh
    linarith only [P.below b w,hh,hw]
  rw [← cross_linear,← cross_linear]
  change a.val v * b.val y - b.val v * a.val y < a.val x * b.val y - b.val x * a.val y
  rw [ha,h.left]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_right hb h.rpos) _

theorem Frame.separate (h : Frame P a b x r y z) (ho : 0 < cross x y) (hi : p x < r)
    (h' : Frame P a d v r y w) (ho' : cross v y < 0) (hi' : p v < r)
    (he : r+a.val x = -a.val v) : False := by
  have h₁ := h.back_strict (v := w) (w := v) (by rw [add_comm w y,add_comm _ v,← add_assoc]; exact h'.sum)
    (by rw [h'.az]; linarith only [he]) hi'
  have h₂ := h'.back_strict (v := z) (w := x) (by rw [add_comm z y,add_comm _ x,← add_assoc]; exact h.sum)
    (by rw [h.az]; linarith only [he]) hi
  have e₁ : cross w y = -cross v y := by
    rw [show w = -(v+y) from eq_neg_of_add_eq_zero_right h'.sum]
    simp [cross]
    ring
  have e₂ : cross z y = -cross x y := by
    rw [show z = -(x+y) from eq_neg_of_add_eq_zero_right h.sum]
    simp [cross]
    ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  have hpos := pos_of_mul_pos_left h.det ho.le
  have hneg : factor (a.val.prod d.val) ≤ 0 := by
    by_contra! hc
    exact h'.det.not_ge (mul_nonpos_of_nonneg_of_nonpos hc.le ho'.le)
  have he' : -cross x y ≤ cross v y := by linarith only [lt_of_mul_lt_mul_left h₁ hpos.le]
  exact h₂.not_ge (mul_le_mul_of_nonpos_left he' hneg)

end GaugePlane.Rim
