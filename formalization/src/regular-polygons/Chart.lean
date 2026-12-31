import RegularMix
import Golden
import Mathlib.Tactic.FinCases

/-! The affine map from the slice coordinates to any orientation of the actual plane. -/
noncomputable section
open Set Real
namespace RegularMix.P5

def L : ℝ := 1+2*t
def H : ℝ := 2 * sin (Real.pi / 5)

lemma L_pos : 0 < L := by unfold L; linarith [t_pos]
lemma H_pos : 0 < H := by
  unfold H
  exact mul_pos (by norm_num)
    (sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))

def rotate (φ x y : ℝ) : E :=
  WithLp.toLp 2 ![x*cos φ - y*sin φ, x*sin φ + y*cos φ]

lemma rot_zero (φ x y : ℝ) : rotate φ x y 0 = x*cos φ - y*sin φ := rfl
lemma rot_one (φ x y : ℝ) : rotate φ x y 1 = x*sin φ + y*cos φ := rfl

def frameLinear (θ : ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] E where
  toFun w := rotate (θ-Real.pi) (L*w.1) (H*w.2)
  invFun p := ((p 0*cos (θ-Real.pi) + p 1*sin (θ-Real.pi))/L,
    (-p 0*sin (θ-Real.pi) + p 1*cos (θ-Real.pi))/H)
  left_inv := by
    intro w
    apply Prod.ext
    · dsimp only
      rw [rot_zero, rot_one]
      apply (div_eq_iff L_pos.ne').mpr
      linear_combination (L*w.1)*Real.sin_sq_add_cos_sq (θ-Real.pi)
    · dsimp only
      rw [rot_zero, rot_one]
      apply (div_eq_iff H_pos.ne').mpr
      linear_combination (H*w.2)*Real.sin_sq_add_cos_sq (θ-Real.pi)
  right_inv := by
    intro p
    ext j
    fin_cases j
    · change rotate _ _ _ 0 = p 0
      rw [rot_zero, mul_div_cancel₀ _ L_pos.ne', mul_div_cancel₀ _ H_pos.ne']
      linear_combination p 0 * Real.sin_sq_add_cos_sq (θ-Real.pi)
    · change rotate _ _ _ 1 = p 1
      rw [rot_one, mul_div_cancel₀ _ L_pos.ne', mul_div_cancel₀ _ H_pos.ne']
      linear_combination p 1 * Real.sin_sq_add_cos_sq (θ-Real.pi)
  map_add' := by
    intro p q
    ext j
    fin_cases j <;> simp [rotate] <;> ring
  map_smul' := by
    intro r p
    ext j
    fin_cases j <;> simp [rotate] <;> ring

def frame (θ : ℝ) : (ℝ × ℝ) ≃L[ℝ] E :=
  (frameLinear θ).toContinuousLinearEquiv

def place (θ : ℝ) (w : ℝ × ℝ) : E := frame θ w + frame θ (-m, 0)

lemma place_cont (θ : ℝ) : Continuous (place θ) :=
  (frame θ).continuous.add continuous_const

lemma place_eq (θ : ℝ) (w : ℝ × ℝ) :
    place θ w = rotate (θ-Real.pi) (L*w.1-1) (H*w.2) := by
  rw [place, ← map_add]
  change rotate (θ-Real.pi) (L*(w.1 + -m)) (H*(w.2+0)) = _
  rw [mul_add, mul_neg, show L*m = 1 from inv_m, add_zero, ← sub_eq_add_neg]

lemma place_sum (θ x y z u v w : ℝ) (h : x+y+z = 3*m) (h' : u+v+w = 0) :
    place θ (x,u) + place θ (y,v) + place θ (z,w) = 0 := by
  unfold place
  simp only [← map_add]
  apply (map_eq_zero_iff _ (frame θ).injective).mpr
  ext <;> simp <;> linarith

lemma rot_proj (φ x y α : ℝ) :
    rotate φ x y 0 * cos (φ+α) + rotate φ x y 1 * sin (φ+α) = x*cos α + y*sin α := by
  rw [rot_zero, rot_one, cos_add, sin_add]
  linear_combination (x*cos α + y*sin α) * Real.sin_sq_add_cos_sq φ

end RegularMix.P5
