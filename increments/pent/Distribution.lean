import Move

/- A scalar feasibility test. The weights for all ten triangles of one
frame are available, including those containing either diagonal. -/
noncomputable section
open MeasureTheory
namespace PentMix.Table.Five

structure Mass where
  ab : ℝ
  bc : ℝ
  cd : ℝ
  da : ℝ
  ac : ℝ
  bd : ℝ
  omitA : ℝ
  omitB : ℝ
  omitC : ℝ
  omitD : ℝ

def Mass.ready (m : Mass) (L : ℝ) : Prop :=
  0 ≤ m.ab ∧ 0 ≤ m.bc ∧ 0 ≤ m.cd ∧ 0 ≤ m.da ∧ 0 ≤ m.ac ∧ 0 ≤ m.bd ∧
  0 ≤ m.omitA ∧ 0 ≤ m.omitB ∧ 0 ≤ m.omitC ∧ 0 ≤ m.omitD ∧
  m.ab+m.bc+m.cd+m.da+m.ac+m.bd = 3*L ∧
  m.ab+m.ac+m.da = L+m.omitA ∧ m.ab+m.bc+m.bd = L+m.omitB ∧
  m.bc+m.cd+m.ac = L+m.omitC ∧ m.cd+m.da+m.bd = L+m.omitD

def Mass.value (m : Mass) (f : C(E,ℝ)) (a b c d s : E) : ℝ :=
  m.ab*row f a b s + m.bc*row f b c s + m.cd*row f c d s + m.da*row f a d s +
  m.ac*row f a c s + m.bd*row f b d s +
  m.omitA*row f b c d + m.omitB*row f a c d +
  m.omitC*row f a b d + m.omitD*row f a b c

variable {P : Set E} {a b c d s x g : E} {f : C(E,ℝ)} {p q L : ℝ}

lemma Mass.nonneg (m : Mass) (hm : m.ready L) (r : Frame P a b c d s g)
    (hf : ∀ t ∈ Dual.slice 5 P g, 0 ≤ ∑ i, f (t i)) : 0 ≤ m.value f a b c d s := by
  obtain ⟨ha,hb,hc,hd,he,hg,hi,hj,hk,hl,hs,hA,hB,hC,hD⟩ := hm
  obtain ⟨u,v,w,z,y,ht,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ :=
    get_rates r.pent hf r.ha r.hb r.hc r.hd r.hs r.sum
  have hsum : m.omitA+m.omitB+m.omitC+m.omitD=2*L := by
    linarith only [hs,hA,hB,hC,hD]
  unfold value
  linarith only [mul_le_mul_of_nonneg_left h₃ ha,mul_le_mul_of_nonneg_left h₈ hb,
    mul_le_mul_of_nonneg_left h₁₀ hc,mul_le_mul_of_nonneg_left h₆ hd,
    mul_le_mul_of_nonneg_left h₅ he,mul_le_mul_of_nonneg_left h₉ hg,
    mul_le_mul_of_nonneg_left h₇ hi,mul_le_mul_of_nonneg_left h₄ hj,
    mul_le_mul_of_nonneg_left h₂ hk,mul_le_mul_of_nonneg_left h₁ hl,
    congrArg (u * ·) hA,congrArg (v * ·) hB,congrArg (w * ·) hC,congrArg (z * ·) hD,
    congrArg (y * ·) hs,congrArg ((u+v+w+z) * ·) hsum,congrArg (L * ·) ht]

def whole (f : C(E,ℝ)) (a b c d : E) : ℝ :=
  det a b c * row f a b c + det a c d * row f a c d

lemma quad_rows (hp : IsPentagon P) (f : C(E,ℝ))
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) :
    whole f a b c d = det a b d * row f a b d + det b c d * row f b c d := by
  have h₁ := row_area_eq hp f ha hb hc
  have h₂ := row_area_eq hp f ha hc hd
  have h₃ := row_area_eq hp f ha hb hd
  have h₄ := row_area_eq hp f hb hc hd
  unfold circulation at h₁ h₂ h₃ h₄
  unfold whole
  linarith only [h₁,h₂,h₃,h₄,(edgeInt_law hp.1 f).1 a c,(edgeInt_law hp.1 f).1 b d]

structure Split where
  alongBD : ℝ
  atA : ℝ
  atB : ℝ
  atC : ℝ
  atD : ℝ

def Split.weights (k : Split) (a b c d s x : E) (p q : ℝ) : Mass :=
  let r := det a d x
  ⟨(k.atD+k.atC)*det a b s-r,
    (k.atD+k.atA)*det b c s-(p+q)*r,
    (k.atA+k.atB)*det c d s-r,
    (k.atB+k.atC)*det d a s,
    (k.atB-k.atD)*det a c s,
    (k.atC-k.atA)*det b d s,
    (k.alongBD-k.atA)*det b c d-(1-q)*r,
    (1-k.alongBD-k.atB)*det a c d,
    (k.alongBD-k.atC)*det a b d,
    (1-k.alongBD-k.atD)*det a b c-(1-p)*r⟩

lemma Split.identity (k : Split) (r : Frame P a b c d s g) (f : C(E,ℝ)) (x : E) (p q : ℝ) :
    whole f a b c d + det a d x * row f a d x =
    (k.weights a b c d s x p q).value f a b c d s +
    det a d x * (row f a d x + row f a b s + row f c d s +
      (1-p)*row f a b c + (1-q)*row f b c d + (p+q)*row f b c s) := by
  have h := quad_rows r.pent f r.ha r.hb r.hc r.hd
  have u := quad_rows r.pent f r.hb r.hc r.hd r.hs
  have v := quad_rows r.pent f r.ha r.hc r.hd r.hs
  have w := quad_rows r.pent f r.ha r.hb r.hd r.hs
  have z := quad_rows r.pent f r.ha r.hb r.hc r.hs
  simp only [Mass.value,weights,det_swap a d s]
  unfold whole at h u v w z ⊢
  linear_combination k.alongBD*h + k.atA*u + k.atB*v + k.atC*w + k.atD*z

theorem split_five (hp : IsPentagon P) (hc : Cycle P a b c d x) (hs : s ∈ P)
    (h₁ : p ∈ Set.Icc (0:ℝ) 1) (h₂ : q ∈ Set.Icc (0:ℝ) 1)
    (hab : det a b s ≠ 0) (hcd : det c d s ≠ 0) (he : moved a d s p q=x)
    (k : Split) (hm : (k.weights a b c d s x p q).ready L) : Mix P 5 := by
  let g := a+b+c+d+s
  have r : Frame P a b c d s g :=
    ⟨hp,hc.mem,hc.next.mem,hc.next.next.mem,hc.next.next.next.mem,hs,rfl⟩
  suffices hj : Joint P 5 g by
    rw [Mix,← hj.sum_eq_centroid hp]
    exact hj
  apply Dual.joint_of_test hp
  intro f hf
  rw [uniformOn,integral_smul_measure,smul_eq_mul,hc.integral_fan hp,
    ← row_tri hp f r.ha r.hb r.hc,← row_tri hp f r.ha r.hc r.hd,
    ← row_tri hp f r.ha r.hd hc.next.next.next.next.mem]
  apply mul_nonneg ENNReal.toReal_nonneg
  rw [← whole,k.identity r f x p q]
  exact add_nonneg (Mass.nonneg _ hm r hf)
    (mul_nonneg hc.ade.le (r.exchange hf hc.next.next.next.next.mem h₁ h₂ hab hcd he))

end PentMix.Table.Five
