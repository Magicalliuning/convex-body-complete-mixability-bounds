import PlaneVolume

/- The oriented section parameters for a triangle are cyclic. -/
noncomputable section
open MeasureTheory Set
namespace GaugePlane
variable {p : V → ℝ} {P : Polygon p} {a b c : P.Face} {x y z : V} {t : ℝ}

def shift (a b : Form) (x : V) : ℝ := 2 + (b x - a x)

def jump (a b c : P.Face) : State → State := rotate (basisFor a.val b.val c.val)

theorem Fit.cycle (h : Fit p a.val x t y z) (ha : a.val x = p x) (hb : b.val y = p y) :
    Fit p b.val y (shift a.val b.val x) z x := by
  have hs : y+z+x = 0 := by rw [add_comm _ x,← add_assoc]; exact h.sum
  have he := gap_sum hb hs
  have hr : gap p b.val x = 2 - shift a.val b.val x := by
    rw [gap,shift,ha]
    ring
  exact ⟨hs,(cross_cycle h.sum).symm ▸ h.orient,by linarith only [he,hr,h.perimeter ha],hr⟩

theorem Fit.jump_eq (h : Fit p a.val x t y z)
    (hf : 0 < factor (frameMap a.val b.val c.val)) (hb : b.val y = p y)
    (hc : c.val z = p z) : jump a b c (x,t) = (y,shift a.val b.val x) := by
  rw [jump,rotate_rule,basisFor_eq hf]
  apply Prod.ext
  · exact (LinearEquiv.symm_apply_eq (basisFor a.val b.val c.val)).mpr (by rw [basisFor_eq hf,h.coords hb hc]; rfl)
  · rfl

structure Patch (P : Polygon p) (a b c : P.Face) (x : V) (t : ℝ) (y z : V) : Prop where
  fit : Fit p a.val x t y z
  orient : 0 < factor (frameMap a.val b.val c.val)
  one : P.Peak a x
  two : P.Peak b y
  three : P.Peak c z

namespace Patch

theorem cycle (h : Patch P a b c x t y z) :
    Patch P b c a y (shift a.val b.val x) z x :=
  ⟨h.fit.cycle h.one.1 h.two.1,by rw [factor_cycle]; exact h.orient,h.two,h.three,h.one⟩

theorem step_eq (h : Patch P a b c x t y z) :
    jump a b c (x,t) = (y,shift a.val b.val x) :=
  h.fit.jump_eq h.orient h.two.1 h.three.1

theorem third (h : Patch P a b c x t y z) :
    jump c a b (jump b c a (jump a b c (x,t))) = (x,t) := by
  rw [h.step_eq,h.cycle.step_eq,h.cycle.cycle.step_eq]
  have he := h.fit.right
  rw [gap,← h.three.1] at he
  exact Prod.ext rfl (show 2 + (a.val z - c.val z) = t by linarith only [he])

theorem ne (h : Patch P a b c x t y z) : a ≠ b := by
  intro he
  have hp := h.orient
  rw [he] at hp
  simp [frameMap,factor,cross] at hp

theorem inside (h : Patch P a b c x t y z) : p x + p (-x) < 2 := by
  obtain ⟨d,hd⟩ := P.hit (-x)
  have hs : y + z = -x := eq_neg_of_add_eq_zero_right (by rw [← add_assoc]; exact h.fit.sum)
  rw [← hs,map_add,hs] at hd
  have he := h.fit.perimeter h.one.1
  by_cases hb : d = b
  · have hc : d ≠ c := hb.symm ▸ h.cycle.ne
    linarith only [he,hd,P.below d y,h.three.2 d hc]
  · linarith only [he,hd,h.two.2 d hb,P.below d z]

theorem data (h : Patch P a b c x t y z) : SectionData P a x t := by
  have hl := h.fit.left
  have hr := h.fit.right
  unfold gap at hl hr
  exact ⟨h.one,h.inside,by linarith only [hl,h.two.2 a h.ne],
    by linarith only [hr,h.three.2 a h.cycle.cycle.ne.symm]⟩

theorem unique (h : Patch P a b c x t y z) {a' b' c' : P.Face} {y' z' : V}
    (h' : Patch P a' b' c' x t y' z') : a = a' ∧ b = b' ∧ c = c' := by
  have ha := P.peak_unique h'.one h.one.1
  subst a'
  obtain ⟨rfl,rfl⟩ := h.fit.unique h.data h'.fit
  exact ⟨rfl,P.peak_unique h'.two h.two.1,P.peak_unique h'.three h.three.1⟩

end Patch
end GaugePlane
