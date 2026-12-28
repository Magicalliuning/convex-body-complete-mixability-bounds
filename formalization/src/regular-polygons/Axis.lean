import Support
import Spline

/-! Pairing every continuous test with the true horizontal density. -/
noncomputable section
open MeasureTheory Set
namespace RegularMix.P5

private lemma affine_int {f : ℝ → ℝ} (hf : Continuous f)
    (p q α β : ℝ) :
    (∫ x in p..q, (α*x + β)*f x) =
    (α*q + β)*prim f q - (α*p + β)*prim f p -
      α*(prim (prim f) q - prim (prim f) p) := by
  have d (x : ℝ) : HasDerivAt (fun y => α*y+β) α x := by
    simpa using (((hasDerivAt_id' x).const_mul α).add_const β)
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (u' := fun _ => α)
    (v := prim f) (fun x _ => d x) (fun x _ => prim_deriv hf x)
    intervalIntegrable_const (hf.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, prim_sub (prim_cont hf)]

theorem width_int {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0 : ℝ)..1, width x * f x) =
    (2+t)*prim (prim f) 1 - (2+2*t)*prim (prim f) t := by
  have h : Continuous (fun x => width x * f x) := width_cont.mul hf
  have hl : (∫ x in (0 : ℝ)..t, width x * f x) = ∫ x in (0 : ℝ)..t, (t*x + t)*f x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le t_pos.le]
    intro x hx
    dsimp only
    rw [width_left hx.2]
    ring
  have hr : (∫ x in t..1, width x * f x) = ∫ x in t..1, ((-(2+t))*x + (2+t))*f x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le t_lt.le]
    intro x hx
    dsimp only
    rw [width_right hx.1]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 t)
    (h.intervalIntegrable t 1), hl, hr, affine_int hf, affine_int hf, prim_zero, prim_zero]
  linear_combination 2 * prim f t * golden

theorem horizontal_test {f : ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ x y z, Good x y z → 0 ≤ f x + f y + f z) :
    0 ≤ ∫ x in (0 : ℝ)..1, width x * f x := by
  have ac := a_lt_t.trans t_lt_c
  have h₁ : 0 ≤ first f :=
    table_test hf hp Good.first Good.second Good.second.swap one_ne_zero a_lt_t.ne ac.ne
  have h₂ : 0 ≤ second f :=
    table_test hf hp Good.first.rot Good.second Good.second.swap a_pos.ne' a_lt_t.ne c_lt.ne'
  have h₃ : 0 ≤ third f :=
    table_test hf hp Good.first.rot Good.second.swap Good.second.swap.rot.rot
      a_pos.ne' ac.ne t_lt.ne'
  have hw := add_nonneg (add_nonneg (mul_nonneg m_pos.le h₁)
    (mul_nonneg (sub_nonneg.mpr m_lt.le) h₂)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2/5) h₃)
  rw [spline_identity hf, ← width_int hf] at hw
  exact nonneg_of_mul_nonneg_right hw (mul_pos (by norm_num) c_pos)

end RegularMix.P5
