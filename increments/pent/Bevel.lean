import PolyVerify

/- Symmetric pentagons cut from squares. We keep the absolute scale
in the formulas to allow integer polynomials throughout a chart. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param
open Normalize
variable {R S M p q : ℝ} {x y : E}

def O := xy 0 0
def B (R : ℝ) := xy R 0
def C (R S : ℝ) := xy R S
def D (R S : ℝ) := xy S R
def E₀ (R : ℝ) := xy 0 R
def shape (R S : ℝ) := hull5 O (B R) (C R S) (D R S) (E₀ R)

def turn (x : E) := xy (x 1) (x 0)

lemma turn_xy (x y : ℝ) : turn (xy x y) = xy y x := rfl

lemma turn_twice (x : E) : turn (turn x) = x := Slide.xy_eta x

lemma turn_det (x y z : E) : det (turn x) (turn y) (turn z) = -det x y z := by
  simp [turn,det,xy]
  ring

lemma ccw (hs : 0 < S) (hr : S < R) : CCW O (B R) (C R S) (D R S) (E₀ R) := by
  have hp := hs.trans hr
  have h₀ := sub_pos.mpr hr
  have hh := mul_pos hp h₀
  have ht := mul_pos hs h₀
  have hk := mul_pos hp hs
  have ho := mul_pos hp hp
  constructor <;> norm_num [O,B,C,D,E₀,xy,det] <;> linarith only [hp,hh,ht,hk,ho,mul_pos h₀ h₀]

lemma pent (hs : 0 < S) (hr : S < R) : IsPentagon (shape R S) := (ccw hs hr).isPentagon

lemma below (hs : 0 < S) (hr : S < R) (hx : x ∈ shape R S) :
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 ≤ R ∧ x 1 ≤ R ∧ x 0+x 1 ≤ R+S := by
  have h := (ccw hs hr).cycle
  have hp := pent hs hr
  have hv := hs.trans hr
  have h₀ := h.left hp hx
  have h₁ := h.next.left hp hx
  have h₂ := h.next.next.left hp hx
  have h₃ := h.next.next.next.left hp hx
  have h₄ := h.next.next.next.next.left hp hx
  simp [det,O,B,C,D,E₀,xy] at h₀ h₁ h₂ h₃ h₄
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply nonneg_of_mul_nonneg_right _ hv
    linarith only [h₄]
  · apply nonneg_of_mul_nonneg_right _ hv
    linarith only [h₀]
  · apply le_of_mul_le_mul_left _ hs
    linarith only [h₁]
  · apply le_of_mul_le_mul_left _ hs
    linarith only [h₃]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hr)
  linarith only [h₂]

lemma inside (hs : 0 < S) (hr : S < R) (h₀ : 0 ≤ x 0) (h₁ : 0 ≤ x 1)
    (h₂ : x 0 ≤ R) (h₃ : x 1 ≤ R) (h₄ : x 0+x 1 ≤ R+S) : x ∈ shape R S := by
  have h := (ccw hs hr).cycle
  have hp := pent hs hr
  have hv := hs.trans hr
  have tri {v w : E} (hu : v ∈ shape R S) (hw : w ∈ shape R S) (hd : 0 < det O v w)
      (ht : 0 ≤ det v w x ∧ 0 ≤ det w O x ∧ 0 ≤ det O v x) : x ∈ shape R S :=
    LocalAreas.subset_triangle hp.2.1 h.mem hu hw ((cell_pos hd).mpr ht)
  by_cases ha : R*x 1 ≤ S*x 0
  · apply tri h.next.mem h.next.next.mem h.abc
    simp [O,B,C,det,xy]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left h₂ hs.le],
      by linarith only [ha],by linarith only [mul_nonneg hv.le h₁]⟩
  by_cases hb : R*x 0 ≤ S*x 1
  · apply tri h.next.next.next.mem h.next.next.next.next.mem h.ade
    simp [O,D,E₀,det,xy]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left h₃ hs.le],
      by linarith only [mul_nonneg hv.le h₀],by linarith only [hb]⟩
  apply tri h.next.next.mem h.next.next.next.mem h.acd
  simp [O,C,D,det,xy]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left h₄ (sub_pos.mpr hr).le],
    by linarith only [hb],by linarith only [ha]⟩

lemma turn_mem (hs : 0 < S) (hr : S < R) (hx : x ∈ shape R S) :
    turn x ∈ shape R S := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := below hs hr hx
  exact inside hs hr h₁ h₀ h₃ h₂ (by change x 1+x 0 ≤ R+S;linarith)

structure Geometry (R S M : ℝ) : Prop where
  pos : 0 < S
  smaller : S < R
  moment : 3*(R^2+2*R*S-S^2)*M = R^3+3*R^2*S-S^3

lemma Geometry.body (h : Geometry R S M) : IsPentagon (shape R S) := pent h.pos h.smaller

lemma x0 (a b : ℝ) : xy a b 0=a := rfl
lemma x1 (a b : ℝ) : xy a b 1=b := rfl

lemma Geometry.mean (h : Geometry R S M) : centroid (shape R S) = xy M M := by
  have hc := (ccw h.pos h.smaller).cycle
  have hp := hc.twice_pos
  ext i
  have ht := hc.mean h.body i
  apply mul_left_cancel₀ hp.ne'
  change twice O (B R) (C R S) (D R S) (E₀ R) * (3*centroid (shape R S) i) = _ at ht
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
    simp only [twice,O,B,C,D,E₀,det,x0,x1] at ht ⊢ <;> linarith only [ht,h.moment]

lemma build (hp : 0 < p) (hq : p < q) :
    Geometry (3*(q^2+2*p*q-p^2)*q) (3*(q^2+2*p*q-p^2)*p) (q^3+3*p*q^2-p^3) := by
  have hd : 0 < q^2+2*p*q-p^2 := by
    nlinarith only [mul_pos hp (hp.trans hq),mul_pos (sub_pos.mpr hq) (add_pos (hp.trans hq) hp)]
  exact ⟨by positivity,mul_lt_mul_of_pos_left hq (by positivity),by ring⟩

end PentMix.Table.Param
