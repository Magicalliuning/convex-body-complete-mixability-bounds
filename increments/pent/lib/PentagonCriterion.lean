import PentagonFan

/-! Conversion from a purely algebraic weighted edge identity to the
original joint law, with no density-approximation or limit premise. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table
variable {P : Set E} {a b c d e s : E} {n : ℕ}

def boundary (F : E → E → ℝ) (a b c d e : E) : ℝ :=
  F a b + F b c + F c d + F d e + F e a

theorem Cycle.boundary_identity (h : Cycle P a b c d e) (hp : IsPentagon P)
    (f : C(E, ℝ)) :
    boundary (edgeInt P f) a b c d e = 2 * ∫ x in P, f x := by
  have h1 := h.mem
  have h2 := h.next.mem
  have h3 := h.next.next.mem
  have h4 := h.next.next.next.mem
  have h5 := h.next.next.next.next.mem
  have he {u v w : E} (hu : u ∈ P) (hv : v ∈ P) (hw : w ∈ P) (hd : 0 < det u v w) :
      edgeInt P f v w + edgeInt P f w u + edgeInt P f u v =
        2 * tri f u v w * det u v w :=
    (div_eq_iff hd.ne').mp (edgeInt_ratio hp f hu hv hw hd.ne')
  rw [h.integral_fan hp f,boundary]
  linarith only [he h1 h2 h3 h.abc, he h1 h3 h4 h.acd, he h1 h4 h5 h.ade,
    (edgeInt_law hp.1 f).1 a c,(edgeInt_law hp.1 f).1 a d]

def Proper (u v w : Fin n → E) : Prop := ∀ i, det (u i) (v i) (w i) ≠ 0

def cost (F : E → E → ℝ) (u v w : Fin n → E) : ℝ :=
  ∑ i, ratio F (u i) (v i) (w i)

/-- Only a path functional on finite segments appears in this implication. -/
def EdgeTest (P : Set E) (a b c d e : E) (n : ℕ) (s : E) : Prop :=
  ∀ F : E → E → ℝ, PathLaw F →
    (∀ u v w : Fin n → E, u ∈ Dual.slice n P s → v ∈ Dual.slice n P s →
      w ∈ Dual.slice n P s → Proper u v w → 0 ≤ cost F u v w) →
    0 ≤ boundary F a b c d e

theorem Cycle.joint_of_edgeTest [NeZero n] (h : Cycle P a b c d e) (hp : IsPentagon P)
    (ht : EdgeTest P a b c d e n s) : Joint P n s := by
  apply Dual.joint_of_test hp
  intro f hf
  rw [uniformOn, integral_smul_measure,smul_eq_mul]
  apply mul_nonneg ENNReal.toReal_nonneg
  suffices h' : 0 ≤ boundary (edgeInt P f) a b c d e by
    rw [h.boundary_identity hp f] at h'
    linarith
  apply ht _ (edgeInt_law hp.1 f)
  intro u v w hu hv hw hd
  unfold cost
  have he (i : Fin n) := edgeInt_ratio hp f (hu.1 i) (hv.1 i) (hw.1 i) (hd i)
  simp_rw [he]
  rw [← Finset.mul_sum]
  exact mul_nonneg (by norm_num) (tri_nonneg hp.2.1 hf hu hv hw)

theorem Cycle.mix_of_edgeTest [NeZero n] (h : Cycle P a b c d e) (hp : IsPentagon P)
    (ht : EdgeTest P a b c d e n s) : Mix P n := by
  have hj := h.joint_of_edgeTest hp ht
  rw [Mix, ← Joint.sum_eq_centroid hp hj]
  exact hj

/-- One finite table certificate.  The boundary equation is an identity on
oriented edges modulo reversal and subdivision only. -/
structure Certificate (P : Set E) (a b c d e : E) (n : ℕ) (s : E) (m : ℕ) where
  u : Fin m → Fin n → E
  v : Fin m → Fin n → E
  w : Fin m → Fin n → E
  weight : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  first : ∀ i, u i ∈ Dual.slice n P s
  second : ∀ i, v i ∈ Dual.slice n P s
  third : ∀ i, w i ∈ Dual.slice n P s
  proper : ∀ i, Proper (u i) (v i) (w i)
  covers : ∀ F, PathLaw F →
    boundary F a b c d e = ∑ i, weight i * cost F (u i) (v i) (w i)

theorem Certificate.test {m : ℕ} (c₀ : Certificate P a b c d e n s m) :
    EdgeTest P a b c d e n s := by
  intro F hF h
  rw [c₀.covers F hF]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (c₀.nonneg i)
    (h _ _ _ (c₀.first i) (c₀.second i) (c₀.third i) (c₀.proper i))

theorem Certificate.mix [NeZero n] {m : ℕ} (c₀ : Certificate P a b c d e n s m)
    (hp : IsPentagon P) (h : Cycle P a b c d e) : Mix P n :=
  h.mix_of_edgeTest hp c₀.test

theorem all_of_edge_tests
    (h : ∀ (P : Set E), IsPentagon P → ∀ a b c d e, Cycle P a b c d e →
      ∀ n : ℕ, 3 ≤ n → n ≤ 5 → ∃ s, EdgeTest P a b c d e n s) : Claim := by
  apply claim_iff.mpr
  intro P hp
  obtain ⟨a,b,c,d,e,hc⟩ := exists_cycle hp
  have go (n : ℕ) (h₁ : 3 ≤ n) (h₂ : n ≤ 5) : Mix P n := by
    have _ : NeZero n := ⟨by omega⟩
    obtain ⟨s,ht⟩ := h P hp a b c d e hc n h₁ h₂
    exact hc.mix_of_edgeTest hp ht
  exact ⟨go 3 (by decide) (by decide),go 4 (by decide) (by decide),go 5 (by decide) (by decide)⟩

end PentMix.Table
