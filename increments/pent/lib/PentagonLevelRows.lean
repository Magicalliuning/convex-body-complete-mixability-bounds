import PentagonLevel

/-! Reorder a calibrated frame and read a four-row table as two pairs
of complementary edges. -/
noncomputable section
namespace PentMix.Table.Level
open Twin

variable {P : Set E} {a b c d s x y z w : E} {h : C(E,ℝ)} {l : Plane} {H J : ℝ}

lemma Fits.left (u : Fits P s a b c d h l H) : Fits P s b a c d h l H := by
  refine ⟨⟨u.pent,u.vb,u.va,u.vc,u.vd,by rw [← u.total]; abel,?_,?_,u.bcd,u.acd⟩,
    u.test,by rw [← u.level]; ring,u.zero₁,u.zero₀,?_,?_⟩
  · rw [det_swap a b]; exact neg_ne_zero.mpr u.abc
  · rw [det_swap a b]; exact neg_ne_zero.mpr u.abd
  · rw [flip,u.zero₂]
  · rw [flip,u.zero₃]

lemma Fits.turn (u : Fits P s a b c d h l H) : Fits P s b c d a h l H := by
  refine ⟨⟨u.pent,u.vb,u.vc,u.vd,u.va,by rw [← u.total]; abel,u.bcd,?_,?_,?_⟩,
    u.test,by rw [← u.level]; ring,?_,?_,?_,u.zero₀⟩
  · rw [det_next a b c]; exact u.abc
  · rw [det_next a b d]; exact u.abd
  · rw [det_next a c d]; exact u.acd
  · rw [rotate u.pent u.va u.vc u.vd u.acd,u.zero₁]
  · rw [rotate u.pent u.va u.vb u.vd u.abd,u.zero₂]
  · rw [rotate u.pent u.va u.vb u.vc u.abc,u.zero₃]

lemma Fits.mid (u : Fits P s a b c d h l H) : Fits P s a c b d h l H :=
  u.turn.left.turn.turn.turn

lemma Fits.right (u : Fits P s a b c d h l H) : Fits P s a b d c h l H :=
  u.turn.turn.left.turn.turn

lemma Fits.rows (u : Fits P s a b c d h l H) : Frame P s ![a,b,c] d := by
  refine ⟨u.pent,?_,u.vd,u.total⟩
  intro i
  fin_cases i
  · exact u.va
  · exact u.vb
  · exact u.vc

structure Stop (L : E → E → E → ℝ) (a b c d z w : E) (J : ℝ) : Prop where
  ab : L a b z+L c d w ≤ J
  cd : L c d z+L a b w ≤ J
  bc : L b c z+L a d w ≤ J
  ad : L a d z+L b c w ≤ J
  ac : L a c z+L b d w ≤ J
  bd : L b d z+L a c w ≤ J

lemma Fits.stop (u : Fits P s a b c d h l H)
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (hw : w ∈ P) (he : x+y+z+w=s) :
    Stop (loss h l H) a b c d z w (H-loss h l H a b x-loss h l H c d y) := by
  have hL := l.sum (he.trans u.total.symm)
  have h₁ := u.rows.couple u.test hx hy hz hw he 2
  have h₂ := u.rows.couple u.test hx hy hw hz (by rw [← he]; abel) 2
  have h₃ := h₁ 0
  have h₄ := h₂ 0
  have h₅ := h₁ 1
  have h₆ := h₂ 1
  have h₇ := h₁ 2
  have h₈ := h₂ 2
  change 0 ≤ (tau h a b x+tau h c d y)+(tau h b c z+tau h a d w) at h₃
  change 0 ≤ (tau h a b x+tau h c d y)+(tau h b c w+tau h a d z) at h₄
  change 0 ≤ (tau h a b x+tau h c d y)+(tau h c a z+tau h b d w) at h₅
  change 0 ≤ (tau h a b x+tau h c d y)+(tau h c a w+tau h b d z) at h₆
  change 0 ≤ (tau h a b x+tau h c d y)+(tau h a b z+tau h c d w) at h₇
  change 0 ≤ (tau h a b x+tau h c d y)+(tau h a b w+tau h c d z) at h₈
  rw [tau_flip h a c] at h₅ h₆
  constructor
  all_goals unfold loss
  · linarith only [hL,u.level,h₇]
  · linarith only [hL,u.level,h₈]
  · linarith only [hL,u.level,h₃]
  · linarith only [hL,u.level,h₄]
  · linarith only [hL,u.level,h₅]
  · linarith only [hL,u.level,h₆]

lemma Fits.nonneg (u : Fits P s a b c d h l H) : 0 ≤ H := by
  have hh := (u.stop u.vc u.va u.vd u.vb (by rw [← u.total]; abel)).ab
  rw [u.zero₂,u.zero₃,u.turn.zero₀,u.turn.turn.right.zero₃] at hh
  linarith

end PentMix.Table.Level
