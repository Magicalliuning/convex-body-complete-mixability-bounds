import SimplexSlice

/- Beta moments and the first two moments of the affine tilt. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

variable {d k : ℕ}

lemma beta_int (hd : 0 < d) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f (beta d) := by
  have := beta_prob hd
  have hs : ∀ᵐ s ∂beta d, s ∈ Icc (0:ℝ) 1 := (beta_ae d).mono fun _ h => Ioo_subset_Icc_self h
  have hi := hf.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := 1)) (μ := beta d)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at hi

lemma beta_aux (hd : 0 < d) (l : ℕ) :
    (∫ s, (1-s)^l ∂beta d) = (d:ℝ) / (d+l:ℕ) := by
  rw [beta_integral]
  simp only [dens, mul_assoc, ← pow_add]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun s : ℝ => s^(d-1+l)), integral_pow,
    sub_self, sub_zero, zero_pow (Nat.succ_ne_zero _), one_pow, sub_zero,
    ← Nat.cast_succ, show (d-1+l).succ = d+l by omega, mul_one_div]

lemma beta_mean (hd : 0 < d) : (∫ s, s ∂beta d) = 1 / ((d:ℝ)+1) := by
  have := beta_prob hd
  have hs := beta_aux hd 1
  simp only [pow_one, integral_sub (integrable_const _) (beta_int hd continuous_id'),
    integral_const, probReal_univ, one_smul, Nat.cast_add, Nat.cast_one] at hs
  rw [show (∫ s, s ∂beta d) = 1 - (d:ℝ) / (d+1) by linarith]
  field_simp
  ring

lemma beta_square (hd : 0 < d) :
    (∫ s, s^2 ∂beta d) = 2 / (((d:ℝ)+1)*(d+2)) := by
  have := beta_prob hd
  have hs := beta_aux hd 2
  have e (s : ℝ) : (1-s)^2 = (1 - 2*s) + s^2 := by ring
  simp_rw [e] at hs
  rw [integral_add (beta_int hd (by fun_prop)) (beta_int hd (by fun_prop)),
    integral_sub (integrable_const _) (beta_int hd (by fun_prop)),
    integral_const, probReal_univ, one_smul, integral_const_mul, beta_mean hd,
    Nat.cast_add, Nat.cast_ofNat] at hs
  rw [show (∫ s, s^2 ∂beta d) = (d:ℝ)/(d+2)-(1-2*(1/(d+1))) by linarith]
  field_simp
  ring

def heightTotal (d k : ℕ) : ℝ := ((k:ℝ)+1)/(d+1)
def heightMean (d k : ℕ) : ℝ := heightTotal d k / k
def bias (d k : ℕ) : ℝ := ((d:ℝ)+2)/(d*k)
def tilt (d k : ℕ) (s : ℝ) : ℝ := 1 + bias d k * (((d:ℝ)+1)*s-1)
def density (d k : ℕ) (s : ℝ) : ℝ := dens d s * tilt d k s

lemma tilt_cont (d k : ℕ) : Continuous (tilt d k) := by unfold tilt; fun_prop
lemma density_cont (d k : ℕ) : Continuous (density d k) := (dens_cont d).mul (tilt_cont d k)

lemma tilt_nonneg (hd : 2 ≤ d) (hk : d ≤ k) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ tilt d k s := by
  have hdp : 0 < d := by omega
  have hkp : 0 < k := by omega
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (d:ℝ) ≤ k := by exact_mod_cast hk
  have hb : 0 ≤ bias d k := by unfold bias; positivity
  have hu : bias d k ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (d:ℝ)*k)).mpr
    nlinarith
  unfold tilt
  nlinarith [mul_nonneg hb (mul_nonneg (by positivity : 0 ≤ (d:ℝ)+1) hs)]

lemma tilt_mass (hd : 0 < d) (k : ℕ) : (∫ s, tilt d k s ∂beta d) = 1 := by
  have := beta_prob hd
  unfold tilt
  rw [integral_add (integrable_const _) (beta_int hd (by fun_prop)), integral_const_mul,
    integral_sub (beta_int hd (by fun_prop)) (integrable_const _), integral_const_mul,
    beta_mean hd, integral_const, probReal_univ, one_smul, mul_one_div,
    div_self (show (d:ℝ)+1 ≠ 0 by positivity), sub_self, mul_zero, add_zero]

lemma tilt_mean (hd : 0 < d) (hk : 0 < k) :
    (∫ s, tilt d k s * s ∂beta d) = heightMean d k := by
  have e (s : ℝ) : tilt d k s * s =
      s + bias d k * (((d:ℝ)+1)*s^2 - s) := by unfold tilt; ring
  simp_rw [e]
  rw [integral_add (beta_int hd continuous_id') (beta_int hd (by fun_prop)), integral_const_mul,
    integral_sub (beta_int hd (by fun_prop)) (beta_int hd continuous_id'), integral_const_mul,
    beta_mean hd, beta_square hd]
  unfold bias heightMean heightTotal
  field_simp
  ring

lemma density_integral (d k : ℕ) (f : ℝ → ℝ) :
    (∫ s, tilt d k s * f s ∂beta d) = ∫ s in (0:ℝ)..1, density d k s * f s := by
  rw [beta_integral]
  simp only [density, mul_assoc]

end SimplexCone
