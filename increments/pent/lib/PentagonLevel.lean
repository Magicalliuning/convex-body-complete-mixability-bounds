import FourBasics

/-! Affine calibration of the four face averages of a balanced frame.
The frame need not be convex and its fourth point may be interior. -/
noncomputable section
open MeasureTheory
namespace PentMix.Table.Level
open Twin

structure Plane where
  x : ℝ
  y : ℝ
  z : ℝ

def Plane.atPt (l : Plane) (a : E) : ℝ := l.x * a 0 + l.y * a 1 + l.z

instance : CoeFun Plane (fun _ => E → ℝ) := ⟨Plane.atPt⟩

variable {P : Set E} {a b c d s x y z w : E} {h : C(E,ℝ)} {l : Plane} {H : ℝ}

lemma Plane.bary (l : Plane) (a b c x : E) :
    det b c x*l a + det c a x*l b + det a b x*l c = det a b c*l x := by
  unfold Plane.atPt
  linear_combination l.x * det_coords a b c x 0 + l.y * det_coords a b c x 1 +
    l.z * det_split a b c x

lemma Plane.sum (l : Plane) (he : a+b+c+d=x+y+z+w) :
    l a + l b + l c + l d = l x + l y + l z + l w := by
  have h₀ := congrArg (fun t : E => t 0) he
  have h₁ := congrArg (fun t : E => t 1) he
  simp only [PiLp.add_apply] at h₀ h₁
  change l.atPt a + l.atPt b + l.atPt c + l.atPt d =
    l.atPt x + l.atPt y + l.atPt z + l.atPt w
  unfold Plane.atPt
  linear_combination l.x*h₀ + l.y*h₁

lemma interpolate3 (hne : det a b c ≠ 0) (r t u : ℝ) :
    ∃ l : Plane, l a = r ∧ l b = t ∧ l c = u := by
  let p := ((t-r)*(c 1-a 1)-(u-r)*(b 1-a 1))/det a b c
  let q := ((u-r)*(b 0-a 0)-(t-r)*(c 0-a 0))/det a b c
  refine ⟨⟨p,q,r-p*a 0-q*a 1⟩,?_,?_,?_⟩
  · change p*a 0+q*a 1+(r-p*a 0-q*a 1)=_
    ring
  · change p*b 0+q*b 1+(r-p*a 0-q*a 1)=_
    unfold p q
    field_simp
    unfold det
    ring
  · change p*c 0+q*c 1+(r-p*a 0-q*a 1)=_
    unfold p q
    field_simp
    unfold det
    ring

def loss (h : C(E,ℝ)) (l : Plane) (H : ℝ) (a b x : E) :=
  H-l a-l b-l x-tau h a b x

lemma flip (h : C(E,ℝ)) (l : Plane) (H : ℝ) (a b x : E) :
    loss h l H a b x = loss h l H b a x := by
  rw [loss,loss,tau_flip h a b]
  ring

lemma rotate (hp : IsPentagon P) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hne : det a b c ≠ 0) (h : C(E,ℝ)) (l : Plane) (H : ℝ) :
    loss h l H b c a = loss h l H a b c := by
  have ht := tau_area hp h hb hc ha
  have hu := tau_area hp h ha hb hc
  rw [det_next] at ht
  unfold circulation at ht hu
  apply mul_left_cancel₀ hne
  unfold loss
  linarith only [ht,hu]

lemma loss_fan (hp : IsPentagon P) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hx : x ∈ P)
    (h : C(E,ℝ)) (l : Plane) (H : ℝ) :
    det b c x*loss h l H b c x + det c a x*loss h l H c a x +
    det a b x*loss h l H a b x = det a b c*loss h l H a b c := by
  have ht := fan_triangle hp h ha hb hc hx
  rw [det_swap a c x,flip h l H c a x]
  unfold loss
  have hu := l.bary a b c x
  have hv := det_split a b c x
  rw [det_swap a c x] at hu hv
  linear_combination (H-l a-l b-l c-l x)*hv + hu - ht

structure Board (P : Set E) (s a b c d : E) : Prop where
  pent : IsPentagon P
  va : a ∈ P
  vb : b ∈ P
  vc : c ∈ P
  vd : d ∈ P
  total : a+b+c+d=s
  abc : det a b c ≠ 0
  abd : det a b d ≠ 0
  acd : det a c d ≠ 0
  bcd : det b c d ≠ 0

structure Fits (P : Set E) (s a b c d : E) (h : C(E,ℝ)) (l : Plane) (H : ℝ) : Prop
    extends Board P s a b c d where
  test : Admits P s h
  level : l a+l b+l c+l d=H
  zero₀ : loss h l H b c d = 0
  zero₁ : loss h l H a c d = 0
  zero₂ : loss h l H a b d = 0
  zero₃ : loss h l H a b c = 0

theorem Board.calibrate (u : Board P s a b c d) (ht : Admits P s h) :
    ∃ l H, Fits P s a b c d h l H := by
  obtain ⟨l,h₁,h₂,h₃⟩ := interpolate3 u.abc (tau h b c d) (tau h a c d) (tau h a b d)
  have h₄ : l d = tau h a b c := by
    have hh := l.bary a b c d
    rw [h₁,h₂,h₃,det_swap a c d] at hh
    apply mul_left_cancel₀ u.abc
    linarith only [hh,fan_triangle u.pent h u.va u.vb u.vc u.vd]
  refine ⟨l,l a+l b+l c+l d,u,ht,rfl,?_,?_,?_,?_⟩
  all_goals unfold loss
  all_goals linarith only [h₁,h₂,h₃,h₄]

end PentMix.Table.Level
