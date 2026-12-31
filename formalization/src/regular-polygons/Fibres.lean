import Averages

/-! A three-edge substitute for the sphere projection on a vertical fibre.
The expectation inequality also covers all degenerate length triples. -/
noncomputable section
open Set
namespace RegularMix.P5

private lemma three_edges {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (pos : ∀ x ∈ Icc (-(b+c)) (b+c), ∀ y ∈ Icc (-(c+a)) (c+a),
      ∀ z ∈ Icc (-(a+b)) (a+b), x + y + z = 0 → 0 ≤ f x + g y + h z) :
    0 ≤ av f (-(b+c)) (b+c) + av g (-(c+a)) (c+a) + av h (-(a+b)) (a+b) := by
  have edge {p p' q q' r r' : ℝ}
      (hp : p ∈ Icc (-(b+c)) (b+c)) (hq : q ∈ Icc (-(c+a)) (c+a))
      (hr : r ∈ Icc (-(a+b)) (a+b)) (hs : p+q+r = 0)
      (hp' : p' ∈ Icc (-(b+c)) (b+c)) (hq' : q' ∈ Icc (-(c+a)) (c+a))
      (hr' : r' ∈ Icc (-(a+b)) (a+b)) (hs' : p'+q'+r' = 0) :
      0 ≤ av f p p' + av g q q' + av h r r' := by
    apply av3 hf hg hh
    intro t ht
    apply pos _ (seg_in hp hp' ht) _ (seg_in hq hq' ht) _ (seg_in hr hr' ht)
    unfold seg
    linear_combination (1-t)*hs + t*hs'
  have x₁ : -(b+c) ∈ Icc (-(b+c)) (b+c) := ⟨le_rfl, by linarith⟩
  have y₁ : c+a ∈ Icc (-(c+a)) (c+a) := ⟨by linarith, le_rfl⟩
  have z₁ : b-a ∈ Icc (-(a+b)) (a+b) := ⟨by linarith, by linarith⟩
  have x₂ : c-b ∈ Icc (-(b+c)) (b+c) := ⟨by linarith, by linarith⟩
  have y₂ : -(c+a) ∈ Icc (-(c+a)) (c+a) := ⟨le_rfl, by linarith⟩
  have z₂ : a+b ∈ Icc (-(a+b)) (a+b) := ⟨by linarith, le_rfl⟩
  have x₃ : b+c ∈ Icc (-(b+c)) (b+c) := ⟨by linarith, le_rfl⟩
  have y₃ : a-c ∈ Icc (-(c+a)) (c+a) := ⟨by linarith, by linarith⟩
  have z₃ : -(a+b) ∈ Icc (-(a+b)) (a+b) := ⟨le_rfl, by linarith⟩
  have e₁ := edge x₁ y₁ z₁ (by ring) x₂ y₂ z₂ (by ring)
  have e₂ := edge x₂ y₂ z₂ (by ring) x₃ y₃ z₃ (by ring)
  have e₃ := edge x₃ y₃ z₃ (by ring) x₁ y₁ z₁ (by ring)
  rw [av_flip g (-(c+a)) (c+a)] at e₁
  rw [av_flip h (-(a+b)) (a+b)] at e₂
  rw [av_flip f (-(b+c)) (b+c)] at e₃
  by_cases hd : 0 < a*c + a*b + b*c
  · apply nonneg_of_mul_nonneg_right _ hd
    have w₁ := mul_nonneg (mul_nonneg ha hc) e₁
    have w₂ := mul_nonneg (mul_nonneg ha hb) e₂
    have w₃ := mul_nonneg (mul_nonneg hb hc) e₃
    linear_combination w₁ + w₂ + w₃ + a * av_cut hf b c + b * av_cut hg c a +
      c * av_cut hh a b
  · have hac : a*c = 0 := by
      linarith only [hd, mul_nonneg ha hc, mul_nonneg ha hb, mul_nonneg hb hc]
    have hab : a*b = 0 := by
      linarith only [hd, mul_nonneg ha hc, mul_nonneg ha hb, mul_nonneg hb hc]
    have hbc : b*c = 0 := by
      linarith only [hd, mul_nonneg ha hc, mul_nonneg ha hb, mul_nonneg hb hc]
    rcases mul_eq_zero.mp hab with ha0|hb0
    · rcases mul_eq_zero.mp hbc with hb0|hc0
      · simpa [ha0, hb0] using e₁
      · simpa [ha0, hc0] using e₃
    · rcases mul_eq_zero.mp hac with ha0|hc0
      · simpa [ha0, hb0] using e₁
      · simpa [hb0, hc0] using e₂

/-- Any additive test nonnegative on the zero-sum plane has nonnegative
sum of interval expectations, including at zero half-width. -/
theorem fibre_test {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) {A B C : ℝ} (hA : A ≤ B+C) (hB : B ≤ C+A) (hC : C ≤ A+B)
    (pos : ∀ x ∈ Icc (-A) A, ∀ y ∈ Icc (-B) B, ∀ z ∈ Icc (-C) C,
      x+y+z = 0 → 0 ≤ f x + g y + h z) :
    0 ≤ av f (-A) A + av g (-B) B + av h (-C) C := by
  let a := (B+C-A)/2
  let b := (C+A-B)/2
  let c := (A+B-C)/2
  have ea : b+c = A := by unfold b c; ring
  have eb : c+a = B := by unfold a c; ring
  have ec : a+b = C := by unfold a b; ring
  have e := three_edges hf hg hh (show 0 ≤ a by unfold a; linarith)
    (show 0 ≤ b by unfold b; linarith) (show 0 ≤ c by unfold c; linarith)
  rwa [ea, eb, ec, imp_iff_right pos] at e

end RegularMix.P5
