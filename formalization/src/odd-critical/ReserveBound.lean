import Reflection
import CriticalBudget

/-! The cost of testing a centred law is bounded by the prescribed budget.
The proof integrates over its full measure, even in the presence of atoms. -/
noncomputable section
open Set MeasureTheory FinanceSym3
namespace OddCritical

variable {d : ℕ} {C : Set (Point d)} {f : Test d}

/-- Transfer the graph estimate to the mean of the shifted observable. -/
private lemma mean_smooth (hd : 3 ≤ d) (ho : Odd d)
    (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (σ : Measure (Point d)) [IsProbabilityMeasure σ] (hσ : ∀ᵐ x ∂σ, x ∈ outer C)
    (hz : (∫ x, x ∂σ) = 0) (hf : BalancedTest (d+1) (outer C) f) :
    (∫ x, smooth C d f x ∂σ) ≤
      (2^d * (1 + ((d:ℝ)+2) * ((d:ℝ)+1))) * ∫ y, f y ∂uniformOn C := by
  let U := ∫ y, f y ∂uniformOn C
  let A := 2^d * U
  let g := smooth C d f
  have hu : 0 ≤ U := core_nonneg hC hs (by omega : 2 ≤ d+1) hf
  have ha : 0 ≤ A := mul_nonneg (by positivity) hu
  have h0 := core_sub hC hs (core_zero hC hs)
  have hc : IsCompact (outer C) := hC.1.smul _
  have hv : Convex ℝ (outer C) := hC.2.1.smul _
  have hp : ∀ x ∈ outer C, g x + g (-x) ≤ 2*A := smooth_pair hC hs hd ho hf
  have hg : Continuous g := smooth_cont hC d f
  have ht := smooth_balanced hC hs hd (by omega : 2 ≤ d+1) hf
  have hm := mid_tuple h0 hv (fun _ hx => outer_neg hs hx) (by omega : 4 ≤ d+1) ht hp
  have he := chord_integral hc hv hσ hz hg
    (by positivity : 0 ≤ ((d+1 : ℕ) : ℝ)*A) (chord_of_mid hv hg hm)
  have hg0 := hp 0 h0
  rw [neg_zero] at hg0
  rw [Nat.cast_succ] at he
  calc
    _ ≤ g 0 + ((d : ℝ)+2)*(((d : ℝ)+1)*A) := he
    _ ≤ A + ((d : ℝ)+2)*(((d : ℝ)+1)*A) :=
      add_le_add_left (by linarith only [hg0] : g 0 ≤ A) _
    _ = (2^d * (1 + ((d:ℝ)+2) * ((d:ℝ)+1))) * U := by unfold A; ring

/-- There is no premise on a coupling of the contaminant or on its density. -/
theorem reserve_bound (hd : 3 ≤ d) (ho : Odd d)
    (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (σ : Measure (Point d)) [IsProbabilityMeasure σ] (hσ : ∀ᵐ x ∂σ, x ∈ outer C)
    (hz : (∫ x, x ∂σ) = 0) (hf : BalancedTest (d+1) (outer C) f) :
    0 ≤ (∫ x, f x ∂σ) + L d * ∫ y, f y ∂uniformOn C := by
  let g := smooth C d f
  have hi := compact_integrable (show IsCompact (outer C) from hC.1.smul _) hσ
    (smooth_cont hC d f)
  have hfg : 0 ≤ ∫ x, f x + (d:ℝ)*g x ∂σ :=
    integral_nonneg_of_ae (hσ.mono fun x hx => first_row hC hs hd hf x hx)
  rw [integral_add (f.integrable σ) (hi.const_mul _),integral_const_mul] at hfg
  have hu := core_nonneg hC hs (by omega : 2 ≤ d+1) hf
  have h := mul_le_mul_of_nonneg_left (mean_smooth hd ho hC hs σ hσ hz hf)
    (by positivity : (0 : ℝ) ≤ d)
  rw [← mul_assoc] at h
  exact hfg.trans (add_le_add_right
    (h.trans (mul_le_mul_of_nonneg_right (cost_le hd) hu)) _)

end OddCritical
