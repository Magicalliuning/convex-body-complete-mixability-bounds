import FanBound
import Rates
noncomputable section
open MeasureTheory
namespace PentMix.Table.Five
variable {P : Set E} {a b c d e : E} {f : C(E,ℝ)} {u v w x y : ℝ}

lemma Rates.next (h : Rates f a b c d e u v w x y) : Rates f b c d e a v w x y u := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  unfold Rates
  rw [row_rot f a b c,row_rot f a b d,row_rot f a b e,
    row_rot f a c d,row_rot f a c e,row_rot f a d e]
  refine ⟨?_,h7,h8,?_,h9,?_,?_,h10,?_,?_,?_⟩ <;> linarith

lemma Rates.lower (h : Rates f a b c d e u v w x y) (hp : IsPentagon P)
    (hc : Cycle P a b c d e) :
    score a b c d e u v w x y ≤ ∫ z in P, f z := by
  rw [hc.integral_fan hp,← row_tri hp f hc.mem hc.next.mem hc.next.next.mem,
    ← row_tri hp f hc.mem hc.next.next.mem hc.next.next.next.mem,
    ← row_tri hp f hc.mem hc.next.next.next.mem hc.next.next.next.next.mem]
  obtain ⟨_,h1,_,_,h4,_,h6,_⟩ := h
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 hc.abc.le)
    (mul_le_mul_of_nonneg_left h4 hc.acd.le)) (mul_le_mul_of_nonneg_left h6 hc.ade.le)

lemma local_max (a b c d e : ℝ) :
    (d ≤ a ∧ c ≤ a) ∨ (e ≤ b ∧ d ≤ b) ∨ (a ≤ c ∧ e ≤ c) ∨
    (b ≤ d ∧ a ≤ d) ∨ (c ≤ e ∧ b ≤ e) := by
  by_contra! hh
  rcases le_total a c with h|h
  · have he := hh.2.2.1 h
    have hb := hh.2.2.2.2 he.le
    have hd := hh.2.1 hb.le
    linarith only [hh.2.2.2.1 hd.le,h,he,hb,hd]
  · have hd : a < d := by
      by_contra! hn
      exact (hh.1 hn).not_ge h
    have hb : d < b := by
      by_contra! hn
      exact (hh.2.2.2.1 hn).not_ge hd.le
    have he : b < e := by
      by_contra! hn
      exact (hh.2.1 hn).not_ge hb.le
    linarith only [hh.2.2.2.2 (show c ≤ e by linarith),he]

lemma Rates.nonneg (h : Rates f a b c d e u v w x y) (hp : IsPentagon P)
    (hc : Centered P a b c d e)
    (hmax : score d e a b c x y u v w ≤ score a b c d e u v w x y ∧
      score c d e a b w x y u v ≤ score a b c d e u v w x y) :
    0 ≤ ∫ z in P, f z :=
  (hc.estimate hp hmax.1 hmax.2 h.1.ge).trans (h.lower hp hc.toCycle)

/-- No rotational or affine symmetry of the vertices is required. -/
theorem Centered.five (h : Centered P a b c d e) (hp : IsPentagon P) : Mix P 5 := by
  apply Dual.joint_of_test hp
  intro f hf
  rw [uniformOn,integral_smul_measure,smul_eq_mul]
  apply mul_nonneg ENNReal.toReal_nonneg
  obtain ⟨u,v,w,x,y,r⟩ := get_rates hp hf h.mem h.next.mem h.next.next.mem
    h.next.next.next.mem h.next.next.next.next.mem h.sum
  rcases local_max (score a b c d e u v w x y) (score b c d e a v w x y u)
    (score c d e a b w x y u v) (score d e a b c x y u v w)
    (score e a b c d y u v w x) with m|m|m|m|m
  · exact r.nonneg hp h m
  · exact r.next.nonneg hp h.next m
  · exact r.next.next.nonneg hp h.next.next m
  · exact r.next.next.next.nonneg hp h.next.next.next m
  · exact r.next.next.next.next.nonneg hp h.next.next.next.next m

end PentMix.Table.Five
