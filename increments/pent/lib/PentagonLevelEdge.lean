import PentagonSingle

/-! The signed weighted loss is an additive boundary functional. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Level
open Twin

variable {P : Set E} {a b c d e s x y z w : E} {h : C(E,ℝ)} {l : Plane} {H J : ℝ}

def planeEdge (l : Plane) (H : ℝ) (a b : E) :=
  det 0 a b*(H-l 0-l a-l b)

lemma planeEdge_law (l : Plane) (H : ℝ) : PathLaw (planeEdge l H) := by
  constructor
  · intro a b
    unfold planeEdge
    rw [det_last_swap]
    ring
  intro a b z hz
  rw [segment_eq_image] at hz
  obtain ⟨t,_,rfl⟩ := hz
  have hA : det 0 a ((1-t) • a+t • b) = t*det 0 a b := by
    rw [det_combo _ _ _ _ _ _ (by ring)]
    simp [det]
  have hB : det 0 ((1-t) • a+t • b) b = (1-t)*det 0 a b := by
    rw [det_last_swap,det_combo _ _ _ _ _ _ (by ring),det_last_swap 0 a b]
    simp [det]
    ring
  have hC : l ((1-t) • a+t • b) = (1-t)*l a+t*l b := by
    simp only [Plane.atPt,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  unfold planeEdge
  rw [hA,hB,hC]
  ring

lemma plane_circ (a b c : E) (l : Plane) (H : ℝ) :
    circulation (planeEdge l H) a b c = det a b c*(H-l a-l b-l c) := by
  have h₁ := det_split a b c 0
  have h₂ := l.bary a b c 0
  rw [det_next (0:E) b c,det_next (0:E) c a,det_next (0:E) a b] at h₁ h₂
  unfold circulation planeEdge
  linear_combination (H-l 0-l a-l b-l c)*h₁ + h₂

def wall (P : Set E) (h : C(E,ℝ)) (l : Plane) (H : ℝ) (a b : E) :=
  planeEdge l H a b - edgeInt P h a b

lemma wall_law (hp : IsPentagon P) (h : C(E,ℝ)) (l : Plane) (H : ℝ) :
    PathLaw (wall P h l H) := by
  have h₁ := planeEdge_law l H
  have h₂ := edgeInt_law hp.1 h
  constructor
  · intro a b
    unfold wall
    rw [h₁.1,h₂.1]; ring
  intro a b z hz
  unfold wall
  rw [h₁.2 _ _ _ hz,h₂.2 _ _ _ hz]; ring

lemma wall_circ (hp : IsPentagon P) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (h : C(E,ℝ)) (l : Plane) (H : ℝ) :
    circulation (wall P h l H) a b c = det a b c * loss h l H a b c := by
  have he := plane_circ a b c l H
  have ht := tau_area hp h ha hb hc
  unfold circulation at he ht
  unfold circulation wall loss
  linarith only [he,ht]

lemma plane_sum (hp : IsPentagon P) (hc : Cycle P a b c d e) (l : Plane) :
    det a b c * (l a+l b+l c) + det a c d * (l a+l c+l d) + det a d e * (l a+l d+l e) =
      twice a b c d e * (3*l (centroid P)) := by
  have hs := hc.mean hp 0
  have ht := hc.mean hp 1
  unfold Plane.atPt
  unfold twice at hs ht ⊢
  linear_combination -l.x * hs - l.y * ht

lemma plane_boundary (hp : IsPentagon P) (hc : Cycle P a b c d e) (l : Plane) (H : ℝ) :
    boundary (planeEdge l H) a b c d e =
      twice a b c d e * (H-3*l (centroid P)) := by
  have h₁ := plane_circ a b c l H
  have h₂ := plane_circ a c d l H
  have h₃ := plane_circ a d e l H
  have hv := (planeEdge_law l H).1
  have ht := plane_sum hp hc l
  unfold circulation at h₁ h₂ h₃
  unfold twice at ht
  unfold twice boundary
  linarith only [h₁,h₂,h₃,ht,hv a c,hv a d]

lemma Fits.center (u : Fits P (4 • centroid P) x y z w h l H) :
    4*l (centroid P) = H := by
  have hc : x+y+z+w=centroid P+centroid P+centroid P+centroid P := by
    rw [u.total]
    abel
  linarith only [l.sum hc,u.level]

theorem Fits.integrate (u : Fits P (4 • centroid P) x y z w h l H)
    (hc : Cycle P a b c d e)
    (hb : boundary (wall P h l H) a b c d e ≤ twice a b c d e * H / 4) :
    0 ≤ ∫ t, h t ∂uniformOn P := by
  have hp := plane_boundary u.pent hc l H
  have ht := hc.boundary_identity u.pent h
  rw [uniformOn,integral_smul_measure,smul_eq_mul]
  apply mul_nonneg ENNReal.toReal_nonneg
  unfold boundary wall at hb
  unfold boundary at hp ht
  linarith only [hb,hp,ht,congrArg (fun r : ℝ => twice a b c d e*r) u.center]

end PentMix.Table.Level
