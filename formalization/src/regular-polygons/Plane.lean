import RegularMix
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer indexing of the supporting lines, genuine rotations, and
a uniform bound on the radius. All definitions use the shared Euclidean plane. -/
noncomputable section
open Set Real MeasureTheory
namespace RegularMix.Rest

def proj (a : ℝ) (x : E) : ℝ := x 0 * cos a + x 1 * sin a
def step (k : ℕ) (j : ℤ) : ℝ := 2 * π * (j : ℝ) / (k : ℝ)

lemma mem_iff {k : ℕ} (hk : 0 < k) (x : E) (θ : ℝ) :
    x ∈ polygon k 0 1 θ ↔ ∀ j : ℤ, proj (θ + step k j) x ≤ 1 := by
  have hp : 0 < (k:ℤ) := by exact_mod_cast hk
  have hr : 0 < (k:ℝ) := by exact_mod_cast hk
  constructor
  · intro hx j
    have hr0 := Int.emod_nonneg j hp.ne'
    have hrk := Int.emod_lt_of_pos j hp
    let i : Fin k := ⟨(j % (k:ℤ)).toNat, by omega⟩
    have hj : (i.val:ℝ) + (k:ℝ) * ((j / (k:ℤ) : ℤ) : ℝ) = (j:ℝ) := by
      have e : (i.val:ℤ) + (k:ℤ) * (j / (k:ℤ)) = j := by
        simp only [i, Int.toNat_of_nonneg hr0, Int.emod_add_mul_ediv]
      exact_mod_cast e
    have he : θ + step k j = angle k θ i + ((j / (k:ℤ) : ℤ):ℝ) * (2*π) := by
      unfold angle step
      rw [← hj]
      field_simp
      ring
    have h := hx i
    simp only [PiLp.zero_apply, sub_zero] at h
    rw [he, proj, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    exact h
  · intro h i
    simpa only [proj, step, Int.cast_natCast, PiLp.zero_apply, sub_zero, angle]
      using h i.val

def turn (a : ℝ) (x : E) : E :=
  WithLp.toLp 2 ![x 0 * cos a - x 1 * sin a, x 0 * sin a + x 1 * cos a]

lemma turn_zero (a : ℝ) (x : E) :
    turn a x 0 = x 0 * cos a - x 1 * sin a := rfl
lemma turn_one (a : ℝ) (x : E) :
    turn a x 1 = x 0 * sin a + x 1 * cos a := rfl

lemma turn_add (a b : ℝ) (x : E) : turn a (turn b x) = turn (a + b) x := by
  ext i
  fin_cases i <;> simp [turn, cos_add, sin_add] <;> ring

lemma turn_id (x : E) : turn 0 x = x := by
  ext i; fin_cases i <;> simp [turn]

lemma norm_eq_two (x : E) : ‖x‖^2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

lemma norm_turn (a : ℝ) (x : E) : ‖turn a x‖ = ‖x‖ := by
  have h : ‖turn a x‖^2 = ‖x‖^2 := by
    rw [norm_eq_two, norm_eq_two x, turn_zero, turn_one]
    linear_combination ((x 0)^2 + (x 1)^2) * sin_sq_add_cos_sq a
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def rot (a : ℝ) : E ≃ₗᵢ[ℝ] E where
  toFun := turn a
  invFun := turn (-a)
  left_inv x := by rw [turn_add, neg_add_cancel, turn_id]
  right_inv x := by rw [turn_add, add_neg_cancel, turn_id]
  map_add' x y := by ext i; fin_cases i <;> simp [turn] <;> ring
  map_smul' t x := by ext i; fin_cases i <;> simp [turn] <;> ring
  norm_map' x := norm_turn a x

lemma rot_apply (a : ℝ) (x : E) : rot a x = turn a x := rfl

lemma rot_pair (a : ℝ) (x : E) : rot a x + rot (-a) x = (2 * cos a) • x := by
  ext i
  fin_cases i <;> simp [rot_apply,turn] <;> ring

lemma proj_rot (a b : ℝ) (x : E) : proj b (rot a x) = proj (b-a) x := by
  rw [proj, rot_apply, turn_zero, turn_one, proj, cos_sub, sin_sub]; ring

lemma rot_image {k : ℕ} (hk : 0 < k) (θ : ℝ) (j : ℤ) :
    rot (step k j) '' polygon k 0 1 θ = polygon k 0 1 θ := by
  have h (l : ℤ) (x : E) (hx : x ∈ polygon k 0 1 θ) : rot (step k l) x ∈ polygon k 0 1 θ := by
    rw [mem_iff hk] at hx ⊢
    intro i
    rw [proj_rot, show θ + step k i - step k l = θ + step k (i-l) by
      unfold step; rw [Int.cast_sub]; ring]
    exact hx _
  refine Set.Subset.antisymm (Set.image_subset_iff.mpr (h j)) ?_
  intro x hx
  refine ⟨_, h (-j) x hx, ?_⟩
  have hneg : step k (-j) = -(step k j) := by unfold step; rw [Int.cast_neg]; ring
  rw [hneg, rot_apply, rot_apply, turn_add, add_neg_cancel, turn_id]

lemma rot_image_neg {k : ℕ} (hk : 0 < k) (θ : ℝ) (j : ℤ) :
    rot (-(step k j)) '' polygon k 0 1 θ = polygon k 0 1 θ := by
  rw [show -(step k j) = step k (-j) by unfold step; rw [Int.cast_neg]; ring]
  exact rot_image hk θ _

lemma proj_le_norm (a : ℝ) (x : E) : proj a x ≤ ‖x‖ := by
  have h : ‖x‖^2 = proj a x ^ 2 + (x 0 * sin a - x 1 * cos a)^2 := by
    rw [norm_eq_two, proj]
    linear_combination -((x 0)^2+(x 1)^2) * sin_sq_add_cos_sq a
  nlinarith [norm_nonneg x, sq_nonneg (x 0 * sin a - x 1 * cos a)]

lemma radius_bound {k : ℕ} (hk : 3 ≤ k) {θ : ℝ} {x : E} (hx : x ∈ polygon k 0 1 θ) :
    ‖x‖ ≤ 2 := by
  let z : ℂ := ⟨x 0, x 1⟩
  have hn : ‖z‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.normSq_apply, norm_eq_two]
    change x 0 * x 0 + x 1 * x 1 = _
    ring
  have hp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hb : 3 ≤ (k : ℝ) := by exact_mod_cast hk
  let t := (z.arg - θ) * k / (2 * π)
  let j := round t
  have he : z.arg - (θ + step k j) = (t - (j:ℝ)) * (2 * π / k) := by
    unfold t step
    field_simp
    ring
  have ha : |z.arg - (θ + step k j)| ≤ π / 3 := by
    rw [he, abs_mul, abs_of_pos (by positivity : 0 < 2 * π / k)]
    refine (mul_le_mul_of_nonneg_right (abs_sub_round t) (by positivity : 0 ≤ 2 * π / k)).trans ?_
    field_simp
    nlinarith [pi_pos]
  have hb' := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (show π / 3 ≤ π by
    linarith [pi_pos]) ha
  rw [Real.cos_pi_div_three, Real.cos_abs] at hb'
  have hz : ‖z‖ * cos (z.arg - (θ + step k j)) = proj (θ + step k j) x := by
    rw [cos_sub, mul_add, ← mul_assoc, ← mul_assoc, Complex.norm_mul_cos_arg,
      Complex.norm_mul_sin_arg]
    rfl
  have hm := mul_le_mul_of_nonneg_left hb' (norm_nonneg z)
  rw [hz, hn] at hm
  linarith [(mem_iff (by omega : 0 < k) x θ).mp hx j]

lemma compact_unit {k : ℕ} (hk : 3 ≤ k) (θ : ℝ) : IsCompact (polygon k 0 1 θ) := by
  refine (isCompact_closedBall (0:E) 2).of_isClosed_subset (polygon_closed ..) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact radius_bound hk hx

lemma area_unit {k : ℕ} (hk : 3 ≤ k) (θ : ℝ) : AreaOK (polygon k 0 1 θ) := by
  refine ⟨polygon_measurable .., ?_, (compact_unit hk θ).measure_lt_top⟩
  have hsub : Metric.ball (0:E) 1 ⊆ polygon k 0 1 θ := by
    intro x hx j
    rw [Metric.mem_ball, dist_zero_right] at hx
    simp only [PiLp.zero_apply, sub_zero]
    exact (proj_le_norm _ x).trans hx.le
  exact lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume
    (Metric.nonempty_ball.mpr (by norm_num))) (measure_mono hsub)

end RegularMix.Rest
end
