import Gauge
/- The root and two cleared edges can be chosen at every pentagon.
A negative test is scaled to a fixed boundary value. -/
noncomputable section
namespace PentMix.Table.Local
open Level

variable {P : Set E} {n : ℕ} {a b c d e u v r g : E} {F : E → E → ℝ}

lemma choices (hc : Cycle P a b c d e) (g : E) :
    det g (pivot g a b c) (pivot g a b d) ≠ 0 ∨
    det g (pivot g a b c) (pivot g a b e) ≠ 0 ∨
    det g (pivot g a b d) (pivot g a b e) ≠ 0 := by
  have he : det (pivot g a b c) (pivot g a b d) (pivot g a b e) = det c d e := by
    simp only [pivot,det,PiLp.add_apply,PiLp.sub_apply]
    ring
  by_contra! h
  have ht := det_split (pivot g a b c) (pivot g a b d) (pivot g a b e) g
  rw [he,det_next g _ _,det_next g _ _,det_next g _ _] at ht
  rw [det_last_swap g (pivot g a b c) (pivot g a b e),h.1,h.2.1,h.2.2] at ht
  linarith only [ht,hc.cde]

lemma anchored_law (hf : PathLaw F) (l : Plane) (r : E) :
    PathLaw (anchored F l r) := by
  refine ⟨anchored_flip hf l r,?_⟩
  intro i j k hk
  have hh := planeEdge_law l 0
  unfold anchored circulation
  linarith only [hf.2 i j k hk,hh.2 i j k hk,hf.1 r k,hh.1 r k]

lemma path_scale (hf : PathLaw F) (t : ℝ) : PathLaw (fun x y => t * F x y) := by
  constructor
  · intro i j
    simp only [hf.1 i j,mul_neg]
  intro i j k hk
  simp only [hf.2 i j k hk,mul_add]

lemma valid_scale (hv : Valid P n F) (t : ℝ) (ht : 0 ≤ t) :
    Valid P n (fun x y => t * F x y) := by
  intro x y z hx hy hz hn
  have he := mul_nonneg ht (hv x y z hx hy hz hn)
  unfold cost ratio at he ⊢
  simp only [← mul_add, mul_div_assoc, ← Finset.mul_sum]
  exact he

theorem force_at [NeZero n] (hp : IsPentagon P) (hc : Cycle P a b c d e)
    (hn : ¬ Mix P n)
    (hr : det a b u ≠ 0) (hs : det a b v ≠ 0)
    (ht : det (centroid P) (pivot (centroid P) a b u) (pivot (centroid P) a b v) ≠ 0) :
    ∃ G, PathLaw G ∧ pinned a b u b v G ∧ Valid P n G ∧ boundary G a b c d e = -1 := by
  have he : ¬ EdgeTest P a b c d e n (n • centroid P) :=
    fun he => hn (hc.mix_of_edgeTest hp he)
  unfold EdgeTest at he
  push Not at he
  obtain ⟨F,hf,hv,hb⟩ := he
  obtain ⟨l,hl,hm⟩ := exists_pin hf hr hs ht
  have hv' : Valid P n (anchored F l a) := by
    intro x y z hx hy hz hd
    have hd' (k : Fin n) := anchored_ratio hf l a (hd k)
    unfold cost
    simp_rw [hd']
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      plane_total l hl hx.2,plane_total l hl hy.2,plane_total l hl hz.2,zero_add,zero_add,sub_zero]
    exact hv x y z hx hy hz hd
  have hneg : boundary (anchored F l a) a b c d e < 0 := by
    have ha := plane_boundary hp hc l 0
    rw [hl] at ha
    have hh := (planeEdge_law l 0).1
    unfold boundary anchored circulation
    unfold boundary at hb ha
    linarith only [hb,ha,hf.1 a a,hf.1 a b,hf.1 a c,hf.1 a d,hf.1 a e,
      hh a a,hh a b,hh a c,hh a d,hh a e]
  let t := -(boundary (anchored F l a) a b c d e)⁻¹
  have ht' : 0 ≤ t := (neg_pos.mpr (inv_lt_zero.mpr hneg)).le
  have hpath := path_scale (anchored_law hf l a) t
  refine ⟨_,hpath,⟨hpath.1,fun x => by simp only [hm.2.1 x,mul_zero],
    by simp only [hm.2.2.1,mul_zero],by simp only [hm.2.2.2,mul_zero]⟩,valid_scale hv' t ht',?_⟩
  unfold boundary
  simp only [← mul_add]
  change -(boundary (anchored F l a) a b c d e)⁻¹ * boundary (anchored F l a) a b c d e = -1
  rw [neg_mul,inv_mul_cancel₀ hneg.ne]

end PentMix.Table.Local
