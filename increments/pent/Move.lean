import VertexMean

/- Exchange of two entries, adapted to symmetrized triangle costs from
the author's earlier five-point construction. -/
noncomputable section
open Set
namespace PentMix.Table.Five
variable {P : Set E} {a b c d s x y z g : E} {f : C(E,ℝ)} {p q : ℝ}

lemma row_last (f : C(E,ℝ)) (a b c : E) : row f a c b = row f a b c := by unfold row; ring

lemma row_cut (hp : IsPentagon P) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (ht : p ∈ Icc (0:ℝ) 1) (h : det a b c ≠ 0) (f : C(E,ℝ)) :
    p * row f a b (blend c a p) + (1-p) * row f b c (blend c a p) = row f a b c := by
  let y := blend c a p
  have hy : y ∈ P := blend_mem hp.2.1 hc ha ht
  have hi := row_area_eq hp f ha hb hy
  have hj := row_area_eq hp f hb hc hy
  have hk := row_area_eq hp f ha hb hc
  have hv : y ∈ segment ℝ c a := ⟨p,1-p,ht.1,sub_nonneg.mpr ht.2,by ring,rfl⟩
  rw [show det a b y = p * det a b c by
    rw [show y=blend c a p from rfl,blend,det_combo _ _ _ _ _ _ (by ring)]
    simp [det]] at hi
  rw [show det b c y = (1-p) * det a b c by
    rw [show y=blend c a p from rfl,blend,det_combo _ _ _ _ _ _ (by ring),det_next a b c]
    simp [det]] at hj
  have e := edgeInt_law hp.1 f
  apply mul_left_cancel₀ h
  change det a b c * (p * row f a b y + (1-p) * row f b c y) = _
  unfold circulation at hi hj hk
  linarith only [hi,hj,hk,e.1 b y,e.2 c a y hv]

structure Frame (P : Set E) (a b c d s : E) (g : E) : Prop where
  pent : IsPentagon P
  ha : a ∈ P
  hb : b ∈ P
  hc : c ∈ P
  hd : d ∈ P
  hs : s ∈ P
  sum : a+b+c+d+s=g

def moved (a d s : E) (p q : ℝ) := p • a + q • d + (1-p-q) • s

lemma Frame.shift (r : Frame P a b c d s g) (he : moved a d s p q=x) :
    x+blend s a p+blend s d q+c+b=g := by
  rw [← he,← r.sum]
  ext i
  simp only [moved,blend,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma convex_pair {u v z : ℝ} (ht : p ∈ Icc (0:ℝ) 1) (ha : 0 ≤ z+u) (hb : 0 ≤ z+v) :
    0 ≤ z+(p*u+(1-p)*v) :=
  by linarith only [mul_nonneg ht.1 ha,mul_nonneg (sub_nonneg.mpr ht.2) hb]

lemma Frame.combine (r : Frame P a b c d s g) (hf : ∀ t ∈ Dual.slice 5 P g, 0 ≤ ∑ i, f (t i))
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (he : x+y+z+c+b=g)
    (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    0 ≤ row f a d x+
      (p*(row f a b y+row f b s c)+(1-p)*(row f b s y+row f a b c))+
      (q*(row f d c z+row f c s b)+(1-q)*(row f c s z+row f d c b)) := by
  have h := col5 hx hy hz r.hc r.hb he
  have a₀ := col5 r.ha r.hb r.hd r.hs r.hc (s:=g) (by rw [← r.sum]; abel)
  have a₁ := col5 r.ha r.hb r.hc r.hs r.hd (s:=g) (by rw [← r.sum]; abel)
  have a₂ := col5 r.ha r.hs r.hd r.hb r.hc (s:=g) (by rw [← r.sum]; abel)
  have a₃ := col5 r.ha r.hs r.hc r.hb r.hd (s:=g) (by rw [← r.sum]; abel)
  have d₀ := col5 r.hd r.ha r.hc r.hb r.hs (s:=g) (by rw [← r.sum]; abel)
  have d₁ := col5 r.hd r.ha r.hs r.hb r.hc (s:=g) (by rw [← r.sum]; abel)
  have d₂ := col5 r.hd r.hb r.hc r.ha r.hs (s:=g) (by rw [← r.sum]; abel)
  have d₃ := col5 r.hd r.hb r.hs r.ha r.hc (s:=g) (by rw [← r.sum]; abel)
  have h₀ := row_sum r.pent hf a₀ d₀ h
  have h₁ := row_sum r.pent hf a₁ d₁ h
  have h₂ := row_sum r.pent hf a₂ d₂ h
  have h₃ := row_sum r.pent hf a₃ d₃ h
  rw [Fin.sum_univ_five] at h₀ h₁ h₂ h₃
  change 0 ≤ row f a d x+row f b a y+row f d c z+row f s b c+row f c s b at h₀
  change 0 ≤ row f a d x+row f b a y+row f c s z+row f s b c+row f d c b at h₁
  change 0 ≤ row f a d x+row f s b y+row f d c z+row f b a c+row f c s b at h₂
  change 0 ≤ row f a d x+row f s b y+row f c s z+row f b a c+row f d c b at h₃
  rw [row_swap f a b y,row_swap f b s c] at h₀ h₁
  rw [row_swap f b s y,row_swap f a b c] at h₂ h₃
  apply convex_pair hq
  · rw [add_right_comm]
    apply convex_pair hp <;> linarith only [h₀,h₂]
  rw [add_right_comm]
  apply convex_pair hp <;> linarith only [h₁,h₃]

lemma Frame.exchange (r : Frame P a b c d s g) (hf : ∀ t ∈ Dual.slice 5 P g, 0 ≤ ∑ i, f (t i))
    (hx : x ∈ P) (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hab : det a b s ≠ 0) (hcd : det c d s ≠ 0) (he : moved a d s p q=x) :
    0 ≤ row f a d x + row f a b s + row f c d s +
      (1-p)*row f a b c + (1-q)*row f b c d + (p+q)*row f b c s := by
  have ht := r.combine hf hx (blend_mem r.pent.2.1 r.hs r.ha hp)
    (blend_mem r.pent.2.1 r.hs r.hd hq) (r.shift he) hp hq
  have hu := row_cut r.pent r.ha r.hb r.hs hp hab f
  have hv := row_cut r.pent r.hd r.hc r.hs hq (by rwa [det_swap,neg_ne_zero]) f
  rw [row_last f b c s,row_rot f b c s,show row f d c b = row f b c d from by unfold row; ring] at ht
  rw [row_swap f c d s] at hv
  linarith only [ht,hu,hv]

end PentMix.Table.Five
