import EvenPart

/- With three or four partners the noise radius can be increased by 4/3.
   The cost of the graph estimate is then below the three-row budget. -/
noncomputable section
open Set MeasureTheory FinanceSym3 OddCritical Pointwise
namespace PlanarReserve

variable {C : Set E} {a : ℝ} {n k : ℕ} {f : Obs}

theorem many_inside (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (ha : 1 ≤ a) (ha' : a < 2) (hk : 3 ≤ k)
    (x : E) (hx : x ∈ a • C) :
    ∀ u ∈ C, (-(k:ℝ)⁻¹) • x + (4*slack a/3) • u ∈ C := by
  have hk' : 3 ≤ (k:ℝ) := by exact_mod_cast hk
  have hpos : 0 < (k:ℝ) := by linarith
  have ha0 : 0 < a := by linarith
  have hsa := slack_pos ha'
  have ht : a/(k:ℝ) ≤ a/3 := div_le_div_of_nonneg_left ha0.le (by norm_num) hk'
  obtain ⟨v,hv,rfl⟩ := hx
  apply add_inside hC hs (t := a/(k:ℝ)) _ (by positivity) (by positivity)
    (by unfold slack; linarith only [ht,ha])
  refine ⟨-v,(hs v).mp hv,?_⟩
  change (a/(k:ℝ)) • (-v) = (-(k:ℝ)⁻¹) • a • v
  rw [div_eq_mul_inv]
  module

theorem many_cost (ha : a < 2) :
    210*density (4*slack a/3) ≤ cost a := by
  have hp := slack_pos ha
  have he : density (4*slack a/3) = 9/16 * density (slack a) := by
    unfold density
    field_simp
    ring
  rw [he,cost,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by unfold density; positivity)

theorem four_five_bound (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (ha : 1 ≤ a) (ha' : a < 2) (hn : 4 ≤ n) (hn' : n ≤ 5)
    (hf : BalancedTest n (a • C) f) (σ : Measure E) [IsProbabilityMeasure σ]
    (hσ : ∀ᵐ x ∂σ, x ∈ a • C) (hz : (∫ x, x ∂σ) = 0) :
    0 ≤ (∫ x, f x ∂σ) + cost a * ∫ u, f u ∂uniformOn C := by
  obtain ⟨k,hk,hk',rfl⟩ : ∃ k, 3 ≤ k ∧ k ≤ 4 ∧ n = k+1 := ⟨n-1,by omega,by omega,by omega⟩
  let r := 4*slack a/3
  let t := -(k:ℝ)⁻¹
  let g (x : E) := avg C r f (t • x)
  let U := ∫ z, f z ∂uniformOn C
  let A := (5/2:ℝ)*density r*U
  have hr : 0 < r := by have h := slack_pos ha'; unfold r; positivity
  have hsub := core_sub hC hs ha
  have hu : 0 ≤ U := core_nonneg hC hs hsub (by omega : 2 ≤ k+1) hf
  have hA : 0 ≤ A := by unfold A density; positivity
  have hg : Continuous g := (avg_cont hC r f).comp (by fun_prop : Continuous (fun x : E => t • x))
  have hi := many_inside hC hs ha ha' hk
  have htg : BalancedTest (k+1) (a • C) g :=
    avg_balanced hC hs hsub (by omega : 2 ≤ k+1) hf (l := fun x => t • x) hi
      (fun _ he => by rw [← Finset.smul_sum,he,smul_zero])
  have hp (x : E) (hx : x ∈ a • C) : g x + g (-x) ≤ 2*A := by
    have h := avg_pair hC hs hsub hn hn' hf hr (t • x) (hi _ hx)
    unfold g A
    rw [smul_neg]
    change _ ≤ 5*density r*U at h
    linarith only [h]
  have hc := hC.1.smul a
  have hm := upper_by_chords hc (hC.2.1.smul a) (hsub (core_zero hC hs))
    (fun x hx => (scaled_symm hs a x).mp hx) hn hn' hg htg hA hp σ hσ hz
  have hrow (x : E) (hx : x ∈ a • C) : 0 ≤ f x + k * g x := by
    have hkn : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    exact first_row hC hs hsub (by omega : 2 ≤ k) hf x hx (hi x hx)
      (by rw [smul_smul,mul_neg,mul_inv_cancel₀ hkn,neg_one_smul,add_neg_cancel])
  have hsum : 0 ≤ ∫ x, f x + k*g x ∂σ := integral_nonneg_of_ae (hσ.mono hrow)
  rw [integral_add (f.integrable _) ((compact_integrable hc hσ hg).const_mul _),
    integral_const_mul] at hsum
  have hcost : (k:ℝ) * (∫ x, g x ∂σ) ≤ cost a*U := calc
    _ ≤ (k:ℝ)*(21*A) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ 4*(21*A) := mul_le_mul_of_nonneg_right (by exact_mod_cast hk') (by positivity)
    _ = 210*density r*U := by unfold A; ring
    _ ≤ cost a*U := mul_le_mul_of_nonneg_right (many_cost ha') hu
  exact hsum.trans (add_le_add_right hcost _)

end PlanarReserve
