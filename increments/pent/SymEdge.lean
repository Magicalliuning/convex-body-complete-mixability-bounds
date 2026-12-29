import Bevel

/- Pair a table with its coordinate-reversed copy. The signed row
coefficients may be polynomials of either sign. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param
open Normalize
variable {R S M : ℝ} {x y z : E} {G : E → E → ℝ} {n : ℕ}

def turnL : E →ₗ[ℝ] E where
  toFun := turn
  map_add' x y := by
    ext i
    fin_cases i <;> rfl
  map_smul' r x := by
    ext i
    fin_cases i <;> rfl

abbrev Col (R S M : ℝ) (n : ℕ) := Dual.slice n (shape R S) (xy M M)

lemma mirror_col (hs : 0 < S) (hr : S < R) {a : Fin n → E} (ha : a ∈ Col R S M n) :
    (fun i => turn (a i)) ∈ Col R S M n := by
  refine ⟨fun i => turn_mem hs hr (ha.1 i),?_⟩
  change ∑ i, turnL (a i) = _
  rw [← map_sum,ha.2]
  rfl

def Admits (R S M : ℝ) (n : ℕ) (G : E → E → ℝ) :=
  ∀ (a b c : Fin n → E), a ∈ Col R S M n → b ∈ Col R S M n → c ∈ Col R S M n →
    ∀ (d : Fin n → ℝ) (w : ℝ), 0 ≤ w →
      (∀ i, det (a i) (b i) (c i) * d i = w) →
      0 ≤ ∑ i, d i * circulation G (a i) (b i) (c i)

lemma weighted (hp : IsPentagon (shape R S)) {f : C(E,ℝ)}
    (ht : ∀ a ∈ Col R S M n, 0 ≤ ∑ i, f (a i)) :
    Admits R S M n (edgeInt (shape R S) f) := by
  intro a b c ha hb hc d w hw hd
  have he (i) : d i * circulation (edgeInt (shape R S) f) (a i) (b i) (c i) =
      w * (2 * tri f (a i) (b i) (c i)) := by
    rw [← row_area hp f (ha.1 i) (hb.1 i) (hc.1 i),← hd i]
    ring
  simp only [he,← Finset.mul_sum]
  exact mul_nonneg hw (mul_nonneg (by norm_num) (tri_nonneg hp.2.1 ht ha hb hc))

def antisym (G : E → E → ℝ) (x y : E) := G x y - G (turn x) (turn y)

lemma anti_turn (G : E → E → ℝ) (x y : E) :
    antisym G (turn x) (turn y) = - antisym G x y := by
  simp only [antisym,turn_twice]
  ring

lemma anti_reverse (hg : PathLaw G) (x y : E) : antisym G y x = -antisym G x y := by
  unfold antisym
  rw [hg.1 x y,hg.1 (turn x) (turn y)]
  ring

lemma Admits.reverse (hs : 0 < S) (hr : S < R) (h : Admits R S M n G) :
    Admits R S M n (antisym G) := by
  intro a b c ha hb hc d w hw hd
  have h₁ := h a b c ha hb hc d w hw hd
  have h₂ := h _ _ _ (mirror_col hs hr ha) (mirror_col hs hr hb) (mirror_col hs hr hc)
    (fun i => -d i) w hw (fun i => by rw [turn_det,neg_mul_neg,hd])
  have he (i) : d i * circulation (antisym G) (a i) (b i) (c i) =
      d i * circulation G (a i) (b i) (c i) +
      (-d i)*circulation G (turn (a i)) (turn (b i)) (turn (c i)) := by
    unfold circulation antisym
    ring
  simp only [he,Finset.sum_add_distrib]
  exact add_nonneg h₁ h₂

structure Rules (R S M : ℝ) (n : ℕ) (G : E → E → ℝ) : Prop where
  rev : ∀ a b, G b a = -G a b
  mir : ∀ a b, G (turn a) (turn b) = -G a b
  admitTables : Admits R S M n G

lemma Rules.fixed (h : Rules R S M n G) (ha : turn x = x) (hb : turn y = y) :
    G x y = 0 := by
  have e := h.mir x y
  rw [ha,hb] at e
  linarith

lemma anti_boundary (hg : PathLaw G) (R S : ℝ) :
    boundary (antisym G) O (B R) (C R S) (D R S) (E₀ R) =
      2 * boundary G O (B R) (C R S) (D R S) (E₀ R) := by
  unfold boundary antisym
  change G O (B R) - G O (E₀ R) + (G (B R) (C R S) - G (E₀ R) (D R S)) +
    (G (C R S) (D R S) - G (D R S) (C R S)) +
    (G (D R S) (E₀ R) - G (C R S) (B R)) + (G (E₀ R) O - G (B R) O) = _
  rw [hg.1 (E₀ R) O,hg.1 (D R S) (E₀ R),hg.1 (C R S) (D R S),hg.1 (B R) (C R S),
    hg.1 O (B R)]
  ring

theorem from_rules [NeZero n] (hs : 0 < S) (hr : S < R)
    (h : ∀ G, Rules R S M n G → 0 ≤ boundary G O (B R) (C R S) (D R S) (E₀ R)) :
    Published (shape R S) n := by
  have hp := pent hs hr
  apply (published_iff hp n).mpr
  have hJ : Joint (shape R S) n (xy M M) := by
    apply Dual.joint_of_test hp
    intro f hf
    have hg := edgeInt_law hp.1 f
    have ht := h _ ⟨anti_reverse hg,anti_turn _,(weighted hp hf).reverse hs hr⟩
    have he := (ccw hs hr).cycle.boundary_identity hp f
    rw [anti_boundary hg] at ht
    rw [uniformOn,integral_smul_measure,smul_eq_mul]
    apply mul_nonneg ENNReal.toReal_nonneg
    change 0 ≤ 2 * boundary (edgeInt (hull5 O (B R) (C R S) (D R S) (E₀ R)) f) O (B R) (C R S)
      (D R S) (E₀ R) at ht
    rw [he] at ht
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right ht (by norm_num)) (by norm_num)
  rw [Mix,← hJ.sum_eq_centroid hp]
  exact hJ

end PentMix.Table.Param
