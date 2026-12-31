import CriticalHeight
import ScalarDualHeight
import TiltDerivative

/- The precise scalar budget for all k ≥ d. The noncritical branch uses
the derivative bounds and the two families of interval tests directly. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

variable {d k : ℕ} {f : ℝ → ℝ}

lemma shift_expectation (hd : 0 < d) (hk : 0 < k) (hf : Continuous f) (a : ℝ) :
    (∫ t in (0:ℝ)..1, density d k t * shifted f (heightMean d k) a t) =
      ∫ t in (0:ℝ)..1, density d k t * f t := by
  let u := heightMean d k
  have hc := tilt_cont d k
  have e (t) : tilt d k t * shifted f (heightMean d k) a t =
      tilt d k t*f t - 2*a*(tilt d k t*t - tilt d k t*u) := by
    unfold shifted u
    ring
  have h1 : Integrable (fun t => tilt d k t*t) (beta d) := beta_int hd (hc.mul continuous_id')
  have h2 : Integrable (fun t => tilt d k t*u) (beta d) := beta_int hd (hc.mul continuous_const)
  have h3 : Integrable (fun t => 2*a*(tilt d k t*t - tilt d k t*u)) (beta d) :=
    (h1.sub h2).const_mul _
  rw [← density_integral, ← density_integral]
  simp_rw [e]
  rw [integral_sub (beta_int hd (f := fun t => tilt d k t * f t) (hc.mul hf)) h3, integral_const_mul, integral_sub h1 h2,
    integral_mul_const, tilt_mass hd, tilt_mean hd hk, one_mul, show heightMean d k = u from rfl,
    sub_self, mul_zero, sub_zero]

lemma height_positive (hd : 2 ≤ d) (hk : d < k) (hf : Continuous f)
    (ht : Tested k (heightTotal d k) f) :
    0 ≤ ∫ s, tilt d k s * f s ∂beta d := by
  have hp : 0 < k := by omega
  have hq := shrink_positive hd hk
  rw [density_integral]
  have hT : 1 ≤ (k:ℝ) * heightMean d k := by rw [mean_spec hp]; exact total_ge hk.le
  rw [← mean_spec hp d] at ht
  exact scalar_density_test (by omega) hT (mean_inside hd hk) hf ht
    (density_deriv hd k) (shrink_cont d k) (density_end hd k) hq.1 hq.2
    (shift_expectation (by omega) hp hf)

theorem height_bound (hd : 2 ≤ d) (hk : d ≤ k) (hf : Continuous f) {B : ℝ}
    (h : ∀ s : Vec k, (∀ i, s i ∈ Icc (0:ℝ) 1) → (∑ i, s i) = heightTotal d k →
      B ≤ ∑ i, f (s i)) :
    B ≤ (k:ℝ) * ∫ s, tilt d k s * f s ∂beta d := by
  rcases hk.eq_or_lt with h0|hl
  · subst k
    exact height_critical hd hf h
  have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hd' : 0 < d := by omega
  let g := fun s => f s - B / k
  have ht : Tested k (heightTotal d k) g := by
    intro s hs he
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']
    exact sub_nonneg.mpr (h s hs he)
  have hpos := height_positive (f := g) hd hl (hf.sub continuous_const) ht
  have hc := tilt_cont d k
  simp only [g,mul_sub] at hpos
  rw [integral_sub (beta_int hd' (f := fun t => tilt d k t * f t) (hc.mul hf)) (beta_int hd' (f := fun t => tilt d k t * (B/k)) (hc.mul continuous_const)),
    integral_mul_const, tilt_mass hd', one_mul] at hpos
  rw [mul_comm]
  exact (div_le_iff₀ hp).mp (sub_nonneg.mp hpos)

end SimplexCone
