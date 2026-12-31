import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact threshold of section 4 and its comparison with the cost of
the smoothed test. All estimates are uniform in the dimension. -/
noncomputable section
namespace OddCritical

/-- The prescribed budget in the two conclusions. -/
def L (d : ℕ) : ℝ := 2 * d * (20/3 : ℝ)^d + (d : ℝ)^2 * 12^d

lemma L_pos {d : ℕ} (hd : 3 ≤ d) : 0 < L d := by
  have h : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold L
  positivity

private lemma graph_size {d : ℕ} (hd : 3 ≤ d) : (d : ℝ) + 2 ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ m _ ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith only [ih, Nat.cast_nonneg (α := ℝ) m]

lemma cost_le {d : ℕ} (hd : 3 ≤ d) :
    (d : ℝ) * (2^d * (1 + ((d : ℝ)+2) * ((d : ℝ)+1))) ≤ L d := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have h2 : 1 + ((d : ℝ)+2) * ((d : ℝ)+1) ≤ (2^d : ℝ)^2 :=
    (show 1 + ((d : ℝ)+2) * ((d : ℝ)+1) ≤ ((d : ℝ)+2)^2 by linarith only [h1]).trans
      (pow_le_pow_left₀ (by positivity) (graph_size hd) 2)
  have h3 : (2 : ℝ)^d * (2^d)^2 = 8^d := by
    rw [← pow_mul, Nat.mul_comm d 2, pow_mul, ← mul_pow]
    norm_num
  calc
    _ ≤ (d : ℝ) * (2^d * (2^d)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
    _ = (d : ℝ) * 8^d := by rw [h3]
    _ ≤ (d : ℝ)^2 * 12^d := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by norm_num) (by norm_num) d) (by positivity)
        (by positivity)
      simpa only [sq, mul_one] using (mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ d))
    _ ≤ L d := le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ 2 * d * (20/3 : ℝ)^d)

end OddCritical
