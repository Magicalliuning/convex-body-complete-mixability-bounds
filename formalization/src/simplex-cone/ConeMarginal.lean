import ConeRadial

/- Pushforward to the frontier and polar integration for the specified measures. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

open OMA.S_finance_convex_body_complete_mixability
open ConeRows
variable {d : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (E d))

variable {μ : Measure (Vec d)}

lemma test_integrable {X : Type} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    (f : Test d) {g : X → E d} (hg : Measurable g) :
    Integrable (fun x => f (g x)) ρ :=
  (integrable_const ‖f‖).mono' (f.continuous.measurable.comp hg).aestronglyMeasurable
    (Eventually.of_forall fun x => f.norm_coe_le_norm (g x))

lemma sector_average (hd : 0 < d) (hb : ∑ j, b j = 0) (h : Law μ)
    (f : Test d) {g : E d → E d} (hg : Measurable g) :
    (∫ x, f (g x) ∂volumeLaw b) =
      ∫ s, ((d+1:ℕ):ℝ)⁻¹ * ∑ j, ∫ z, f (g ((1-s) • row b j 0 z)) ∂μ ∂beta d := by
  have := h.prob
  have := beta_prob hd
  have := uniformOn_probability (simplex_body b)
  have hi (j) := test_integrable (ρ := volumeLaw b) f (hg.comp (sector_cont b j).measurable)
  rw [sector_integral b hb (fun x => f (g x)) hi (f.continuous.measurable.comp hg)]
  let H := fun j (p : ℝ × Vec d) => (1-p.1) • row b j 0 p.2
  have hC (j) : Continuous (H j) :=
    (continuous_const.sub continuous_fst).smul ((row_cont b j).comp
      (continuous_const.prodMk continuous_snd))
  have hI (j) : Integrable (fun s => ∫ z, f (g (H j (s,z))) ∂μ) (beta d) :=
    (test_integrable (ρ := (beta d).prod μ) f (hg.comp (hC j).measurable)).integral_prod_left
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => hI j)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [row_integral b h hd j (f := fun x => f (g (sector b j x))) ((f.continuous.measurable.comp hg).comp
    (sector_cont b j).measurable) (hi j)]
  apply integral_congr_ae
  filter_upwards [beta_ae d] with s hs
  apply integral_congr_ae
  filter_upwards [h.support] with z hz
  exact congrArg (fun x => f (g x)) (sector_row b j (Ioo_subset_Icc_self hs) hz)

lemma cone_average (hd : 0 < d) (hb : ∑ j, b j = 0) (h : Law μ) (f : Test d) :
    (∫ x, f x ∂coneLaw b) =
      ((d+1:ℕ):ℝ)⁻¹ * ∑ j, ∫ z, f (row b j 0 z) ∂μ := by
  have := beta_prob hd
  rw [coneLaw, integral_map (ray_meas b hb).aemeasurable f.continuous.aestronglyMeasurable,
    sector_average b hd hb h f (ray_meas b hb)]
  have hc (a : ℝ) : (∫ _ : ℝ, a ∂beta d) = a := by
    rw [integral_const, probReal_univ, one_smul]
  rw [← hc (((d+1:ℕ):ℝ)⁻¹ * ∑ j, ∫ z, f (row b j 0 z) ∂μ)]
  apply integral_congr_ae
  filter_upwards [beta_ae d] with s hs
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  apply integral_congr_ae
  filter_upwards [h.support] with z hz
  exact congrArg f (ray_boundary b hb (row_face b j hz) (sub_pos.mpr hs.2))

lemma polar_substitution (hd : 0 < d) (F : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    r^d * (∫ s, F (r*(1-s)) ∂beta d) = ∫ t in (0:ℝ)..r, (d:ℝ)*t^(d-1)*F t := by
  rcases hr.eq_or_lt with h0|hp
  · subst r; rw [zero_pow hd.ne', zero_mul, intervalIntegral.integral_same]
  rw [beta_integral]
  unfold dens
  let G := fun t : ℝ => (d:ℝ)*t^(d-1)*F t
  rw [intervalIntegral.integral_comp_sub_left (fun s => (d:ℝ)*s^(d-1)*F (r*s)),
    sub_self, sub_zero, ← intervalIntegral.integral_const_mul]
  have he (s : ℝ) : r^d*((d:ℝ)*s^(d-1)*F (r*s)) = r * G (r*s) := by
    unfold G
    rw [mul_pow, show r^d = r^(d-1)*r by rw [← pow_succ, Nat.sub_add_cancel hd]]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left G hp.ne',
    mul_zero, mul_one, smul_eq_mul, mul_inv_cancel_left₀ hp.ne']

lemma simplex_polar (hd : 0 < d) (hb : ∑ j, b j = 0) (h : Law μ) :
    Polar (volumeLaw b) (coneLaw b) := by
  intro f r hr
  have he : value (volumeLaw b) f r = ∫ s, value (coneLaw b) f (r*(1-s)) ∂beta d := by
    rw [value, sector_average b hd hb h f (g := fun x => r • x) (by fun_prop)]
    apply integral_congr_ae
    refine Eventually.of_forall fun s => ?_
    let F := f.compContinuous (⟨fun x => (r*(1-s)) • x, by fun_prop⟩ : C(E d,E d))
    simp only [← mul_smul]
    exact (cone_average b hd hb h F).symm
  rw [he]
  exact polar_substitution hd (value (coneLaw b) f) hr.1

end SimplexCone
