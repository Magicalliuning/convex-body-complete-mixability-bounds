import Fibres

/- For fixed zero-sum triples, every permutation gives a feasible planar
triple. Average the six inequalities with a nonnegative linear weight. -/
noncomputable section
open MeasureTheory Set CentralInterval SquareFan
namespace ParaShell

variable {F : Plane → ℝ} {s t u x y z v : ℝ}

lemma triple_abs (hs : s ∈ J) (ht : t ∈ J) (hu : u ∈ J) (he : s+t+u=0) :
    |s| + |t| + |u| ≤ 2 := by
  obtain ⟨_,_⟩ := hs
  obtain ⟨_,_⟩ := ht
  obtain ⟨_,_⟩ := hu
  simp only [abs_eq_max_neg,max_def]
  split_ifs <;> linarith

lemma triple_weight (hs : s ∈ J) (ht : t ∈ J) (hu : u ∈ J) (he : s+t+u=0)
    (hx : x ∈ J) (hy : y ∈ J) (hz : z ∈ J) (hv : |v| ≤ 1) :
    0 ≤ 2 - v*(s*x + t*y + u*z) := by
  apply sub_nonneg.mpr
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) hv).trans
  have ha {i j : ℝ} (hj : j ∈ J) : |i*j| ≤ |i| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hj)
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add (ha hx) (ha hy))) (ha hz)).trans
    (triple_abs hs ht hu he)

def tilted (v : ℝ) (F : Plane → ℝ) (a : Plane) := (4/3 - v*a.1*a.2)*F a

lemma triple_nine (h : Good F) (hv : |v| ≤ 1)
    (hs : s ∈ J) (ht : t ∈ J) (hu : u ∈ J) (he : s+t+u=0)
    (hx : x ∈ J) (hy : y ∈ J) (hz : z ∈ J) (he' : x+y+z=0) :
    0 ≤ (tilted v F (s,x) + tilted v F (t,x) + tilted v F (u,x)) +
        (tilted v F (s,y) + tilted v F (t,y) + tilted v F (u,y)) +
        (tilted v F (s,z) + tilted v F (t,z) + tilted v F (u,z)) := by
  have aux {a b c : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hc : c ∈ J) (he'' : a+b+c=0) :
      0 ≤ (2-v*(s*a+t*b+u*c))*(F (s,a)+F (t,b)+F (u,c)) :=
    mul_nonneg (triple_weight hs ht hu he ha hb hc hv) (h.sections hs ht hu he _ ha _ hb _ hc he'')
  have h₁ := aux hx hy hz he'
  have h₂ := aux hx hz hy (by linarith only [he'])
  have h₃ := aux hy hx hz (by linarith only [he'])
  have h₄ := aux hy hz hx (by linarith only [he'])
  have h₅ := aux hz hx hy (by linarith only [he'])
  have h₆ := aux hz hy hx (by linarith only [he'])
  rw [show u = -s-t by linarith only [he],show z = -x-y by linarith only [he']] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  simp only [tilted]
  linear_combination (h₁+h₂+h₃+h₄+h₅+h₆)/3

lemma tilted_pos (hc : Continuous F) (h : Good F) (hv : |v| ≤ 1) :
    0 ≤ av (tilted v F) := by
  have hh : Continuous (tilted v F) := by unfold tilted; fun_prop
  apply U_triple (V_c hh)
  intro s hs t ht u hu he
  unfold V
  rw [← U_add (row_c hh s) (row_c hh t),
    ← U_add (f := fun x => row (tilted v F) s x + row (tilted v F) t x)
      ((row_c hh s).add (row_c hh t)) (row_c hh u)]
  refine U_triple (f := fun x => row (tilted v F) s x + row (tilted v F) t x +
    row (tilted v F) u x) (((row_c hh s).add (row_c hh t)).add (row_c hh u)) ?_
  intro x hx y hy z hz he'
  exact triple_nine h hv hs ht hu he hx hy hz he'

def Xpart (F : Plane → ℝ) (a : Plane) := a.1 * F a
def Ypart (F : Plane → ℝ) (a : Plane) := a.2 * F a

lemma av_sub {G : Plane → ℝ} (hf : Continuous F) (hg : Continuous G) :
    av (fun a => F a - G a) = av F - av G := by
  rw [av_eq (by fun_prop),av_eq hf,av_eq hg,integral_sub (square_int hf) (square_int hg)]

lemma av_mul (c : ℝ) (G : Plane → ℝ) : av (fun a => c*G a) = c * av G := by
  change U (fun x => U (fun y => c*G (x,y))) = c * av G
  simp_rw [U_mul]
  rfl

lemma tilt_cost {p q : ℝ} (hc : Continuous F) (h : Good F) (hp : |p| ≤ 11/20)
    (hq : |q| ≤ 11/20) : 9*p*q*av (Xpart (Ypart F)) ≤ 363/100 * av F := by
  have hv : |400/121*p*q| ≤ 1 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 400/121)]
    linarith only [mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 400/121))
      hq (abs_nonneg q) (by norm_num)]
  have ht := tilted_pos hc h hv
  have he : tilted (400/121*p*q) F = fun a =>
      4/3*F a - (400/121*p*q) * Xpart (Ypart F) a := by
    funext a
    unfold tilted Xpart Ypart
    ring
  rw [he, av_sub (F := fun a => 4/3*F a) (G := fun a => (400/121*p*q)*Xpart (Ypart F) a)
    (by fun_prop) (by unfold Xpart Ypart; fun_prop), av_mul, av_mul] at ht
  linarith only [ht]

end ParaShell
