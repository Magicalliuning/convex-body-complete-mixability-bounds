import SliceMoments

/- The critical d heights are sampled from the d-coordinate simplex tilted
by one minus the sum of squares. Only testing identities are needed here. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

variable {d : ℕ}

def factor (d : ℕ) : ℝ := ((d:ℝ)+1) / (d-1)
def weight (x : Vec d) : ℝ := factor d * (1 - energy x)

lemma weight_cont (d : ℕ) : Continuous (weight (d := d)) :=
  continuous_const.mul (continuous_const.sub (energy_cont d))

lemma weight_nn (hd : 2 ≤ d) {x : Vec d} (hx : x ∈ Δ d) : 0 ≤ weight x := by
  have ht : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  exact mul_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr ht.le))
    (sub_nonneg.mpr (energy_le hx))

lemma weight_mass (hd : 2 ≤ d) {μ : Measure (Vec d)} (hμ : Law μ) :
    (∫ x, weight x ∂μ) = 1 := by
  have := hμ.prob
  have ht : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  unfold weight
  rw [integral_const_mul, integral_sub (integrable_const _) (simplex_integrable hμ (energy_cont d)),
    energy_mean (show 0 < d by omega) hμ, integral_const, probReal_univ, one_smul]
  unfold factor
  field_simp [(sub_pos.mpr ht).ne']
  ring

lemma weight_conditional (hd : 0 < d) {ν : Measure (Vec d)} (hν : Law ν)
    (j : Fin (d+1)) (s : ℝ) :
    (∫ z, weight (insert j s z) ∂ν) =
      factor (d+1) * (1 - (s^2 + (1-s)^2 * (2/((d:ℝ)+1)))) := by
  have := hν.prob
  have hi := simplex_integrable hν (energy_cont d)
  have ha : Integrable (fun z => s^2 + (1-s)^2 * energy z) ν :=
    (integrable_const _).add (hi.const_mul _)
  simp only [weight, insert_energy]
  rw [integral_const_mul, integral_sub (integrable_const _) ha,
    integral_add (integrable_const _) (hi.const_mul _),
    integral_const_mul, energy_mean hd hν]
  simp only [integral_const, probReal_univ, one_smul]

lemma critical_identity (hd : 0 < d) (s : ℝ) :
    dens d s * (factor (d+1) * (1 - (s^2+(1-s)^2 * (2/((d:ℝ)+1))))) =
      dens (d+1) s * tilt (d+1) (d+1) s := by
  unfold dens factor tilt bias
  rw [Nat.add_sub_cancel, show (1-s)^d = (1-s)^(d-1)*(1-s) by
    rw [← pow_succ, Nat.sub_add_cancel hd]]
  simp only [Nat.cast_succ, add_sub_cancel_right]
  field_simp
  ring

lemma critical_marginal (hd : 2 ≤ d) {μ : Measure (Vec d)} (hμ : Law μ)
    (j : Fin d) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, weight x * f (x j) ∂μ) = ∫ s, tilt d d s * f s ∂beta d := by
  cases d with
  | zero => omega
  | succ n =>
    have hn : 0 < n := by omega
    obtain ⟨ν,hν⟩ := exists_law hn
    rw [slice_integral hn hμ hν j (f := fun x => weight x * f (x j))
      ((weight_cont _).mul (hf.comp (continuous_apply _))), beta_integral, beta_integral]
    simp only [insert_same, integral_mul_const, weight_conditional hn hν,
      ← mul_assoc, critical_identity hn]

theorem height_critical (hd : 2 ≤ d)
    {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ}
    (h : ∀ s : Vec d, (∀ i, s i ∈ Icc (0:ℝ) 1) → (∑ i, s i) = heightTotal d d →
      B ≤ ∑ i, f (s i)) :
    B ≤ (d:ℝ) * ∫ s, tilt d d s * f s ∂beta d := by
  obtain ⟨μ,hμ⟩ := exists_law (show 0 < d by omega)
  have := hμ.prob
  have ht : heightTotal d d = 1 := div_self (by positivity)
  let F := fun i (x : Vec d) => weight x * f (x i)
  have hi (i) : Integrable (F i) μ :=
    simplex_integrable hμ ((weight_cont d).mul (hf.comp (continuous_apply i)))
  have hp : (fun x => weight x * B) ≤ᵐ[μ] (fun x => ∑ i, F i x) := by
    filter_upwards [hμ.support] with x hx
    dsimp only [F]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h x (mem_unit hx) (hx.2.trans ht.symm)) (weight_nn hd hx)
  have hl := integral_mono_ae ((simplex_integrable hμ (weight_cont d)).mul_const B)
    (integrable_finsetSum _ (fun i _ => hi i)) hp
  rw [integral_mul_const, weight_mass hd hμ, one_mul,
    integral_finsetSum _ (fun i _ => hi i)] at hl
  simpa only [F, critical_marginal hd hμ _ hf, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using hl

end SimplexCone
