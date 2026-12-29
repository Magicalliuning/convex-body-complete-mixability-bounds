import BaseLens

/- Centroid formulas during a parallel slide. We allow flattened boundary
edges and repeated middle vertices at the endpoints. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Slide
open Pair
variable {a a₀ a₁ b c d e : E} {u v : ℝ}

def partner (a b c d e : E) := mid (fanLeft a b c d e) (fanRight a b c d e)

def shift (a b e : E) (t : ℝ) := a + t • (e-b)

lemma shift_h (a b e : E) (t : ℝ) : det b e (shift a b e t) = det b e a := by
  simp only [det,shift,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  ring

lemma shift_l (a b c e : E) (t : ℝ) :
    det (shift a b e t) b c = det a b c + t * det b c e := by
  simp only [det,shift,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  ring

lemma shift_r (a b d e : E) (t : ℝ) :
    det (shift a b e t) d e = det a d e - t * det b d e := by
  simp only [det,shift,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  ring

lemma twice_alt (a b c d e : E) :
    twice a b c d e = det b e a + det b c d + det b d e := by
  unfold twice det
  ring

lemma shift_twice (a b c d e : E) (t : ℝ) :
    twice (shift a b e t) b c d e = twice a b c d e := by
  rw [twice_alt,shift_h,twice_alt]

lemma partner_height (a b c d e : E) :
    det b e (partner a b c d e) =
      - (1/2:ℝ) * ((1-det a b c / twice a b c d e) * det b d e +
        (1-det a d e / twice a b c d e) * det b c e) := by
  unfold partner mid fanLeft fanRight blend
  rw [det_combo _ _ _ _ _ _ (by norm_num),det_combo _ _ _ _ _ _ (by ring),
    det_combo _ _ _ _ _ _ (by ring),show det b e b = 0 by simp [det],
    show det b e e = 0 by simp [det],show det b e d = -det b d e by unfold det; ring,
    show det b e c = -det b c e by unfold det; ring]
  ring

lemma shift_partner (a b c d e : E) (t : ℝ) :
    det b e (partner (shift a b e t) b c d e) = det b e (partner a b c d e) := by
  rw [partner_height,partner_height,shift_twice,shift_l,shift_r]
  ring

lemma partner_interp (ha : twice a₀ b c d e = twice a b c d e)
    (hb : twice a₁ b c d e = twice a b c d e)
    (hw : u+v=1) (he : u • a₀ + v • a₁ = a) :
    u • (a₀+partner a₀ b c d e) + v • (a₁+partner a₁ b c d e) =
      a + partner a b c d e := by
  have h (x y : E) : det a x y = u * det a₀ x y + v * det a₁ x y := by
    rw [← det_next a x y,← det_next a₀ x y,← det_next a₁ x y,← he,det_combo _ _ _ _ _ _ hw]
  rw [smul_add,smul_add,add_add_add_comm,he]
  congr 1
  unfold partner mid fanLeft fanRight blend
  rw [ha,hb,h b c,h d e]
  ext j
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  rw [show v=1-u by linarith only [hw]]
  ring

structure Floor (b c d e : E) : Prop where
  bcd : 0 ≤ det b c d
  bce : 0 < det b c e
  bde : 0 < det b d e
  cde : 0 ≤ det c d e

structure Panel (a b c d e : E) : Prop extends Floor b c d e where
  high : 0 < det b e a
  abc : 0 ≤ det a b c
  acd : 0 ≤ det a c d
  ade : 0 ≤ det a d e

lemma Panel.abd (h : Panel a b c d e) : 0 ≤ det a b d := by
  apply nonneg_of_mul_nonneg_right _ h.bce
  rw [show det b c e * det a b d =
      det a b c * det b d e + det b e a * det b c d by unfold det; ring]
  exact add_nonneg (mul_nonneg h.abc h.bde.le) (mul_nonneg h.high.le h.bcd)

lemma Panel.ace (h : Panel a b c d e) : 0 ≤ det a c e := by
  apply nonneg_of_mul_nonneg_right _ h.bde
  rw [show det b d e * det a c e =
      det a d e * det b c e + det b e a * det c d e by unfold det; ring]
  exact add_nonneg (mul_nonneg h.ade h.bce.le) (mul_nonneg h.high.le h.cde)

lemma Panel.roof (h : Panel a b c d e) : Roof a b e {b,c,d,e} := by
  refine ⟨by simp,by simp,h.high,?_,?_,?_⟩
  all_goals
    intro z hz
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with hz|hz|hz|hz <;> subst z
  · simp [det]
  · rw [show det b e c = -det b c e by unfold det; ring]
    exact neg_nonpos.mpr h.bce.le
  · rw [show det b e d = -det b d e by unfold det; ring]
    exact neg_nonpos.mpr h.bde.le
  · simp [det]
  · simp [det]
  · exact h.abc
  · exact h.abd
  · rw [← det_next a b e]
    exact h.high.le
  · rw [det_next b e a]
    exact h.high.le
  · rw [det_next c e a,det_next a c e]
    exact h.ace
  · rw [det_next d e a,det_next a d e]
    exact h.ade
  · simp [det]

lemma Panel.pos (h : Panel a b c d e) : 0 < twice a b c d e := by
  rw [twice_alt]
  exact add_pos (add_pos_of_pos_of_nonneg h.high h.bcd) h.bde

lemma Panel.mem (h : Panel a b c d e) : partner a b c d e ∈ body a {b,c,d,e} := by
  apply mid_mem (body_convex a {b,c,d,e})
  · refine blend_mem (body_convex _ _) (base _ (by simp)) (base _ (by simp))
      ⟨div_nonneg h.abc h.pos.le,(div_le_one h.pos).mpr ?_⟩
    unfold twice
    linarith only [h.acd,h.ade]
  refine blend_mem (body_convex _ _) (base _ (by simp)) (base _ (by simp))
    ⟨div_nonneg h.ade h.pos.le,(div_le_one h.pos).mpr ?_⟩
  unfold twice
  linarith only [h.abc,h.acd]

end PentMix.Table.Slide
