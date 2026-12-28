import Strict
noncomputable section
namespace PentMix.Table.Local
open Level
variable {P : Set E} {a b c d e r i j u v g : E} {n : ℕ} {F : E → E → ℝ}

def anchored (F : E → E → ℝ) (l : Plane) (r x y : E) :=
  circulation F r x y + circulation (planeEdge l 0) r x y

lemma anchored_zero (hf : PathLaw F) (l : Plane) (r x : E) : anchored F l r r x = 0 := by
  unfold anchored circulation
  have hp := (planeEdge_law l 0).1
  linarith only [hf.1 r x,hf.1 r r,hp r x,hp r r]

lemma anchored_flip (hf : PathLaw F) (l : Plane) (r x y : E) :
    anchored F l r y x = - anchored F l r x y := by
  unfold anchored circulation
  have hp := (planeEdge_law l 0).1
  linarith only [hf.1 r x,hf.1 r y,hf.1 x y,hp r x,hp r y,hp x y]

lemma anchored_ratio (hf : PathLaw F) (l : Plane) (r : E) (hn : det a b c ≠ 0) :
    ratio (anchored F l r) a b c = ratio F a b c - (l a + l b + l c) := by
  unfold ratio
  rw [div_sub' hn]
  apply congrArg (· / det a b c)
  have hp := (planeEdge_law l 0).1
  have he := plane_circ a b c l 0
  unfold anchored circulation
  unfold circulation at he
  linarith only [hf.1 r a,hf.1 r b,hf.1 r c,hp r a,hp r b,hp r c,he]

lemma plane_total (l : Plane) (hl : l g = 0) {x : Fin n → E} (h : ∑ k, x k = n • g) :
    ∑ k, l (x k) = 0 := by
  have he (j : Fin 2) : (∑ k, x k j) = (n:ℝ) * g j := by
    have H := congrArg (EuclideanSpace.proj j) h
    rw [map_sum,map_nsmul,nsmul_eq_mul] at H
    exact H
  simp only [Plane.atPt,Finset.sum_add_distrib,← Finset.mul_sum,he,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change l.x * g 0 + l.y * g 1 + l.z = 0 at hl
  linear_combination (n:ℝ)*hl

def pivot (g r a b : E) := r+a+b-g-g

lemma at_pivot (l : Plane) (hl : l g=0) (r a b : E) :
    l (pivot g r a b) = l r + l a + l b := by
  have h := l.sum (show pivot g r a b + g + g + g = r+a+b+g by unfold pivot; abel)
  linarith only [h,hl]

def pinned (r i j u v : E) (F : E → E → ℝ) : Prop :=
  (∀ x y, F y x = - F x y) ∧ (∀ x, F r x = 0) ∧ F i j = 0 ∧ F u v = 0

lemma exists_pin (hf : PathLaw F) (hi : det r i j ≠ 0) (hu : det r u v ≠ 0)
    (hn : det g (pivot g r i j) (pivot g r u v) ≠ 0) :
    ∃ l : Plane, l g = 0 ∧ pinned r i j u v (anchored F l r) := by
  obtain ⟨l,hl,h₁,h₂⟩ := interpolate3 hn 0 (ratio F r i j) (ratio F r u v)
  rw [at_pivot l hl,ratio,eq_div_iff hi] at h₁
  rw [at_pivot l hl,ratio,eq_div_iff hu] at h₂
  refine ⟨l,hl,anchored_flip hf l r,anchored_zero hf l r,?_,?_⟩
  all_goals unfold anchored; rw [plane_circ]; unfold circulation; linarith only [h₁,h₂]

def Valid (P : Set E) (n : ℕ) (F : E → E → ℝ) : Prop :=
  ∀ x y z : Fin n → E, x ∈ Dual.slice n P (n • centroid P) →
    y ∈ Dual.slice n P (n • centroid P) → z ∈ Dual.slice n P (n • centroid P) →
    Proper x y z → 0 ≤ cost F x y z

theorem mix_pinned [NeZero n] (hp : IsPentagon P) (hc : Cycle P a b c d e)
    (hi : det r i j ≠ 0) (hu : det r u v ≠ 0)
    (hn : det (centroid P) (pivot (centroid P) r i j) (pivot (centroid P) r u v) ≠ 0)
    (h : ∀ G, pinned r i j u v G → Valid P n G → 0 ≤ boundary G a b c d e) :
    Mix P n := by
  apply hc.mix_of_edgeTest (s:=n • centroid P) hp
  intro F hf ht
  obtain ⟨l,hl,hm⟩ := exists_pin hf hi hu hn
  have hv : Valid P n (anchored F l r) := by
    intro x y z hx hy hz hd
    have he (k : Fin n) := anchored_ratio hf l r (hd k)
    unfold cost
    simp_rw [he]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      plane_total l hl hx.2,plane_total l hl hy.2,plane_total l hl hz.2,zero_add,zero_add,sub_zero]
    exact ht x y z hx hy hz hd
  have he := h _ hm hv
  have hb := plane_boundary hp hc l 0
  rw [hl] at hb
  have hh := (planeEdge_law l 0).1
  unfold boundary anchored circulation at he
  unfold boundary at hb ⊢
  linarith only [he,hb,hf.1 r a,hf.1 r b,hf.1 r c,hf.1 r d,hf.1 r e,
    hh r a,hh r b,hh r c,hh r d,hh r e]

end PentMix.Table.Local
