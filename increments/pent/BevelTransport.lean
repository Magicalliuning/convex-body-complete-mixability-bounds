import SymEdge

/- Return from polynomial coordinates to the clipped unit square.
Use the closedness of the exact normalized feasibility set to include
finite endpoints of the parameter intervals. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Param
open Normalize
variable {p a b R S t : ℝ} {P : Set E} {o r s : E} {n : ℕ}

lemma push (h : Published P n) (hd : det 0 r s ≠ 0) (o : E) :
    Published (frame o r s '' P) n := by
  obtain ⟨μ,hμ,hm,z,hz⟩ := h
  obtain ⟨ν,hν,he,hs⟩ := frame_joint (o:=o) hd (show Joint P n z from ⟨μ,hμ,hm,hz⟩)
  exact ⟨ν,hν,he,_,hs⟩

lemma unit_of_scaled (hr : 0 < R) (he : S = R*p) (h : Published (shape R S) n) :
    Published (shape 1 p) n := by
  have hd : det 0 (xy R⁻¹ 0) (xy 0 R⁻¹) ≠ 0 := by
    simp [det,xy,hr.ne']
  have hv (x y : ℝ) :
      frame 0 (xy R⁻¹ 0) (xy 0 R⁻¹) (xy x y) = xy (x*R⁻¹) (y*R⁻¹) := by
    rw [frame_xy]
    ext j
    fin_cases j <;> simp [xy]
  have hi := push h hd 0
  unfold shape O B C D E₀ at hi ⊢
  rw [frame_hull5] at hi
  have h' : S*R⁻¹=p := by rw [he,mul_comm R,mul_assoc,mul_inv_cancel₀ hr.ne',mul_one]
  simp only [hv,h',zero_mul,mul_inv_cancel₀ hr.ne'] at hi
  exact hi

def skip (p : ℝ) : Skip.Par := (1-p^2,p,p*(1-p),p)

lemma valid (hp : 0 < p) (hq : p < 1) : Skip.Valid (skip p) := by
  change Skip.Shape (1-p^2) p (p*(1-p)) p
  have hr := sub_pos.mpr hq
  have hs := mul_pos hp hr
  refine ⟨?_,hp,hs,hp,?_,hq.le,?_,?_,?_⟩
  · linarith only [hs,hq]
  · linarith only [sq_nonneg p]
  · linarith only [hs]
  · linarith only [hq]
  · exact le_of_eq (by ring)

lemma skip_forward (p : ℝ) :
    frame (xy 0 1) (xy (-p) (p-1)) (xy 1 (-1)) '' shape 1 p = Skip.body (skip p) := by
  rw [shape,← hull5_next O,← hull5_next (B 1),frame_hull5]
  change _ = Skip.core (1-p^2) p (p*(1-p)) p
  rw [Skip.as_hull]
  congr 1 <;> ext j <;> fin_cases j <;>
    norm_num [O,B,C,D,E₀,frame,xy,PiLp.add_apply,PiLp.smul_apply] <;> ring

lemma skip_back (p : ℝ) :
    frame (xy 1 p) (xy (-1) (1-p)) (xy (-1) (-p)) '' Skip.body (skip p) = shape 1 p := by
  change _ '' Skip.core (1-p^2) p (p*(1-p)) p = _
  rw [shape,← hull5_next O,← hull5_next (B 1),Skip.as_hull,frame_hull5]
  congr 1 <;> ext j <;> fin_cases j <;>
    norm_num [O,B,C,D,E₀,frame,xy,PiLp.add_apply,PiLp.smul_apply] <;> ring

lemma criterion [NeZero n] (hp : 0 < p) (hq : p < 1) :
    Published (shape 1 p) n ↔ skip p ∈ Skip.feasible n := by
  rw [← Skip.mix_iff (valid hp hq),← published_iff (Skip.isPentagon (valid hp hq))]
  constructor
  · intro h
    rw [← skip_forward]
    exact push h (by simp [det,xy]) _
  intro h
  rw [← skip_back]
  exact push h (by simp [det,xy]) _

theorem extend_chart [NeZero n] (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (h : ∀ p ∈ Ioo a b, Published (shape 1 p) n)
    (hp : 0 < p) (hq : p < 1) (hx : p ∈ Icc a b) :
    Published (shape 1 p) n := by
  have hc : Continuous skip := by unfold skip;fun_prop
  have hs : Ioo a b ⊆ skip ⁻¹' Skip.feasible n := fun x hx =>
    (criterion (ha.trans_lt hx.1) (hx.2.trans_le hb)).mp (h x hx)
  have he := closure_minimal hs ((Skip.closed_feasible n).preimage hc)
  rw [closure_Ioo hab.ne] at he
  exact (criterion hp hq).mpr (he hx)

lemma chart_transfer (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) [NeZero n]
    {R S : ℝ → ℝ} (h₁ : ∀ t, 0 ≤ t → 0 < S t ∧ S t < R t)
    (h₂ : ∀ t : ℝ, S t * (1+t) = R t * (a+b*t))
    (h₃ : ∀ t, 0 ≤ t → Published (shape (R t) (S t)) n)
    (hp : 0 < p) (hq : p < 1) (hx : p ∈ Icc a b) :
    Published (shape 1 p) n := by
  apply extend_chart ha hb hab _ hp hq hx
  intro x hw
  have hl := sub_pos.mpr hw.1
  have hr := sub_pos.mpr hw.2
  let t := (x-a)/(b-x)
  have ht : 0 ≤ t := (div_pos hl hr).le
  apply unit_of_scaled ((h₁ t ht).1.trans (h₁ t ht).2) _ (h₃ t ht)
  have he : a+b*t=x*(1+t) := by unfold t;field_simp;ring
  apply mul_right_cancel₀ (by linarith only [ht] : 1+t ≠ 0)
  rw [h₂,he,mul_assoc]

theorem counts (hp : 0 < p) (hq : p < 1)
    (h₃ : Published (shape 1 p) 3) (h₄ : Published (shape 1 p) 4)
    (h₅ : Published (shape 1 p) 5) (n : ℕ) (hn : 3 ≤ n) :
    Published (shape 1 p) n := by
  have hk := pent hp hq
  exact (published_iff hk _).mpr ((mix_all_iff _).mpr ⟨(published_iff hk _).mp h₃,
    (published_iff hk _).mp h₄,(published_iff hk _).mp h₅⟩ n hn)

end PentMix.Table.Param
