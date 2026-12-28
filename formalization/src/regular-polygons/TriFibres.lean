import Slice
import MergeIntervals

/-! In the triangular chart the half-width is 1-x. The chosen grouping
is allowed to depend on the horizontal coordinates: only a pointwise
test inequality is integrated, never a family of chosen couplings. -/
noncomputable section
open Set Real MeasureTheory
namespace RegularMix.Triangular
open Slice

def w (x : ℝ) := 1-x
lemma w_cont : Continuous w := by unfold w; fun_prop
lemma wm {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : w x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

private def side (x y : ℝ) (j : Fin 3) : Prop :=
  (3*x-1)*cos (angle 3 π j) + √3*y*sin (angle 3 π j) ≤ 1

private lemma side0 (x y : ℝ) : side x y 0 ↔ 0 ≤ x := by
  unfold side angle; norm_num

private lemma side1 (x y : ℝ) : side x y 1 ↔ -y ≤ w x := by
  rw [side, show angle 3 π 1 = 2*π - π/3 by unfold angle; norm_num; ring,
    cos_two_pi_sub, sin_two_pi_sub, cos_pi_div_three, sin_pi_div_three, w]
  have h : √3*y* -(√3/2) = -(3*y/2) := by
    linear_combination -y/2 * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  rw [h]
  constructor <;> intro h' <;> linarith

private lemma side2 (x y : ℝ) : side x y 2 ↔ y ≤ w x := by
  rw [side, show angle 3 π 2 = π/3 + 2*π by unfold angle; norm_num; ring,
    cos_add_two_pi, sin_add_two_pi, cos_pi_div_three, sin_pi_div_three, w]
  have h : √3*y*(√3/2) = 3*y/2 := by
    linear_combination y/2 * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  rw [h]
  constructor <;> intro h' <;> linarith

lemma chart_mem (θ : ℝ) (p : ℝ × ℝ) :
    chart θ 3 (√3) p ∈ polygon 3 0 1 θ ↔ p ∈ region 1 w := by
  rw [chart_sides]
  change (∀ i, side p.1 p.2 i) ↔ _
  constructor
  · intro h
    have h1 := (side1 _ _).mp (h 1)
    have h2 := (side2 _ _).mp (h 2)
    exact ⟨⟨(side0 _ _).mp (h 0), by unfold w at h1 h2; linarith⟩,neg_le.mp h1,h2⟩
  · intro h i
    fin_cases i
    · exact (side0 _ _).mpr h.1.1
    · exact (side1 _ _).mpr (neg_le.mp h.2.1)
    · exact (side2 _ _).mpr h.2.2

variable {F : ℝ × ℝ → ℝ}

private lemma merge4 (hf : Continuous F) (ht : Test 4 1 (1/3) w F) {a b c d : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hc : c ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (hs : a+b+c+d = 4/3) (he : 2/3 ≤ a+b) :
    0 ≤ vertical w F a + vertical w F b + vertical w F c + vertical w F d := by
  have cf (x : ℝ) : Continuous (fun y => F (x,y)) := by fun_prop
  apply four_intervals (cf a) (cf b) (cf c) (cf d) (wm ha) (wm hb) (wm hc) (wm hd)
    (by unfold w; linarith) (by unfold w; linarith)
  intro s h1 t h2 u h3 v h4 hz
  have hm (i : Fin 4) : (![a,b,c,d] i, ![s,t,u,v] i) ∈ region 1 w := by
    fin_cases i
    · exact ⟨ha,h1⟩
    · exact ⟨hb,h2⟩
    · exact ⟨hc,h3⟩
    · exact ⟨hd,h4⟩
  have h := ht _ _ hm (by simp [Fin.sum_univ_four]; linarith) (by rw [Fin.sum_univ_four]; exact hz)
  rw [Fin.sum_univ_four] at h
  exact h

lemma fibres4 (hf : Continuous F) (ht : Test 4 1 (1/3) w F) {a b c d : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hc : c ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1)
    (hs : a+b+c+d = 4/3) :
    0 ≤ vertical w F a + vertical w F b + vertical w F c + vertical w F d := by
  by_cases he : 2/3 ≤ a+b
  · exact merge4 hf ht ha hb hc hd hs he
  · linarith [merge4 hf ht hc hd ha hb (by linarith) (by linarith)]

private lemma merge5 (hf : Continuous F) (ht : Test 5 1 (1/3) w F) {a b c d e : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hc : c ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1) (he : e ∈ Icc (0:ℝ) 1)
    (hs : a+b+c+d+e = 5/3) (hu : 1/3 ≤ a+b) (hv : 1/3 ≤ c+d) :
    0 ≤ vertical w F a + vertical w F b + vertical w F c + vertical w F d + vertical w F e := by
  have cf (x : ℝ) : Continuous (fun y => F (x,y)) := by fun_prop
  apply five_intervals (cf a) (cf b) (cf c) (cf d) (cf e)
    (wm ha) (wm hb) (wm hc) (wm hd) (wm he)
    (by unfold w; linarith) (by unfold w; linarith) (by unfold w; linarith)
  intro s h1 t h2 u h3 v h4 z h5 hz
  have hm (i : Fin 5) : (![a,b,c,d,e] i, ![s,t,u,v,z] i) ∈ region 1 w := by
    fin_cases i
    · exact ⟨ha,h1⟩
    · exact ⟨hb,h2⟩
    · exact ⟨hc,h3⟩
    · exact ⟨hd,h4⟩
    · exact ⟨he,h5⟩
  have h := ht _ _ hm (by simp [Fin.sum_univ_five]; linarith) (by rw [Fin.sum_univ_five]; exact hz)
  rw [Fin.sum_univ_five] at h
  exact h

lemma fibres5 (hf : Continuous F) (ht : Test 5 1 (1/3) w F) {a b c d e : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hc : c ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1) (he : e ∈ Icc (0:ℝ) 1)
    (hs : a+b+c+d+e = 5/3) (hu : 1/3 ≤ a+d) (hv : a+d ≤ 1) :
    0 ≤ vertical w F a + vertical w F b + vertical w F c + vertical w F d + vertical w F e := by
  by_cases h : 1/3 ≤ b+c
  · linarith [merge5 hf ht ha hd hb hc he (by linarith) hu h]
  · linarith [merge5 hf ht ha hd hb he hc (by linarith) hu (by linarith [hb.1])]

end RegularMix.Triangular
end
