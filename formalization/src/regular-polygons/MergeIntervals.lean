import Fibres
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Two deterministic shares of an interval, used to turn four or five
slice averages into the three-interval theorem of the companion package. -/
noncomputable section
open Set
namespace RegularMix.Slice
open P5 (seg av fibre_test)

def join (A B : ℝ) (f g : ℝ → ℝ) (z : ℝ) : ℝ :=
  f (A/(A+B) * z) + g (B/(A+B) * z)

def avg (A : ℝ) (f : ℝ → ℝ) := av f (-A) A

lemma join_cont {f g : ℝ → ℝ} (A B : ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (join A B f g) := by unfold join; fun_prop

lemma join_avg {A B : ℝ} {f g : ℝ → ℝ} (h : 0 < A+B) (hf : Continuous f) (hg : Continuous g) :
    av (join A B f g) (-(A+B)) (A+B) = avg A f + avg B g := by
  have he (c t : ℝ) : c/(A+B) * seg (-(A+B)) (A+B) t = seg (-c) c t := by
    unfold seg; field_simp
  unfold avg av join
  simp_rw [he]
  exact intervalIntegral.integral_add
    ((hf.comp (by unfold seg; fun_prop : Continuous (seg (-A) A))).intervalIntegrable _ _)
    ((hg.comp (by unfold seg; fun_prop : Continuous (seg (-B) B))).intervalIntegrable _ _)

lemma join_point {A B z : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (h : 0 < A+B)
    (hz : z ∈ Icc (-(A+B)) (A+B)) :
    A/(A+B)*z ∈ Icc (-A) A ∧ B/(A+B)*z ∈ Icc (-B) B ∧
    A/(A+B)*z + B/(A+B)*z = z := by
  have hp (c : ℝ) (hc : 0 ≤ c) : c/(A+B)*z ∈ Icc (-c) c := by
    have hl := mul_le_mul_of_nonneg_left hz.1 (div_nonneg hc h.le)
    have hu := mul_le_mul_of_nonneg_left hz.2 (div_nonneg hc h.le)
    rw [mul_neg, div_mul_cancel₀ _ h.ne'] at hl
    rw [div_mul_cancel₀ _ h.ne'] at hu
    exact ⟨hl,hu⟩
  exact ⟨hp A ha, hp B hb, by rw [← add_mul, ← add_div, div_self h.ne', one_mul]⟩

lemma four_intervals {A B C D : ℝ} {f g h i : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hi : Continuous i)
    (ha : A ∈ Icc (0:ℝ) 1) (hb : B ∈ Icc (0:ℝ) 1)
    (hc : C ∈ Icc (0:ℝ) 1) (hd : D ∈ Icc (0:ℝ) 1)
    (hs : A+B+C+D = 8/3) (he : A+B ≤ 4/3)
    (pos : ∀ a ∈ Icc (-A) A, ∀ b ∈ Icc (-B) B, ∀ c ∈ Icc (-C) C,
      ∀ d ∈ Icc (-D) D, a+b+c+d = 0 → 0 ≤ f a + g b + h c + i d) :
    0 ≤ avg A f + avg B g + avg C h + avg D i := by
  have he' : 0 < A+B := by linarith [hc.2,hd.2]
  rw [← join_avg he' hf hg]
  apply fibre_test (join_cont _ _ hf hg) hh hi (by linarith) (by linarith [hc.2]) (by linarith [hd.2])
  intro x hx c hcc d hdd hz
  obtain ⟨hp,hq,hr⟩ := join_point ha.1 hb.1 he' hx
  exact pos _ hp _ hq c hcc d hdd (by rw [hr,hz])

lemma five_intervals {A B C D E : ℝ} {f g h i j : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hi : Continuous i)
    (hj : Continuous j)
    (ha : A ∈ Icc (0:ℝ) 1) (hb : B ∈ Icc (0:ℝ) 1)
    (hc : C ∈ Icc (0:ℝ) 1) (hd : D ∈ Icc (0:ℝ) 1) (hu : E ∈ Icc (0:ℝ) 1)
    (hs : A+B+C+D+E = 10/3) (he : A+B ≤ 5/3) (he' : C+D ≤ 5/3)
    (pos : ∀ a ∈ Icc (-A) A, ∀ b ∈ Icc (-B) B, ∀ c ∈ Icc (-C) C,
      ∀ d ∈ Icc (-D) D, ∀ e ∈ Icc (-E) E, a+b+c+d+e = 0 → 0 ≤ f a + g b + h c + i d + j e) :
    0 ≤ avg A f + avg B g + avg C h + avg D i + avg E j := by
  have hp : 0 < A+B := by linarith [hu.2]
  have hq : 0 < C+D := by linarith [hu.2]
  rw [add_assoc (avg A f + avg B g), ← join_avg hp hf hg, ← join_avg hq hh hi]
  apply fibre_test (join_cont _ _ hf hg) (join_cont _ _ hh hi) hj
    (by linarith) (by linarith) (by linarith [hu.2])
  intro x hx y hy e hee hz
  obtain ⟨ha0,hb0,hx0⟩ := join_point ha.1 hb.1 hp hx
  obtain ⟨hc0,hd0,hy0⟩ := join_point hc.1 hd.1 hq hy
  have h0 := pos _ ha0 _ hb0 _ hc0 _ hd0 e hee (by linarith)
  unfold join
  linarith

end RegularMix.Slice
end
