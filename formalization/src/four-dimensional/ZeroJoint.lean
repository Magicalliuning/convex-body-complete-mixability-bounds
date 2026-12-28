import FinanceSharp
import CoreHull
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Test functions on the compact zero-sum slice. We use the cyclic symmetrization
from EmpiricalCoupling on test functions before applying the existing positive
representation lemma. Thus the resulting single measure has all the required
marginals, and the sum is exactly the prescribed zero. -/
noncomputable section
open Set MeasureTheory CompactlySupported FinanceSym3
namespace Reserve4

abbrev Test := BoundedContinuousFunction Point ℝ

def Joint (n : ℕ) (ν : Measure Point) : Prop :=
  ∃ π : Measure (Fin n → Point), IsProbabilityMeasure π ∧
    (∀ i, π.map (fun x => x i) = ν) ∧ ∀ᵐ x ∂π, ∑ i, x i = 0

def BalancedTest (n : ℕ) (S : Set Point) (f : Point → ℝ) : Prop :=
  ∀ x : Fin n → Point, (∀ i, x i ∈ S) → ∑ i, x i = 0 → 0 ≤ ∑ i, f (x i)

def slice (n : ℕ) (S : Set Point) : Set (Fin n → Point) :=
  {x | (∀ i, x i ∈ S) ∧ ∑ i, x i = 0}

variable {S : Set Point} {n : ℕ} {ν : Measure Point}

lemma slice_compact (hc : IsCompact S) : IsCompact (slice n S) :=
  (isCompact_pi_infinite (fun _ : Fin n => hc)).inter_right
    (isClosed_eq (by fun_prop : Continuous (fun x : Fin n → Point => ∑ i, x i)) continuous_const)

private def testSum (n : ℕ) (S : Set Point) [CompactSpace (slice n S)] :
    (Fin n → Test) →ₗ[ℝ] C_c(slice n S,ℝ) where
  toFun w := {
    toFun := fun x => ∑ i, w i (x.val i)
    continuous_toFun := continuous_finsetSum _ fun i _ =>
      (w i).continuous.comp ((continuous_apply i).comp continuous_subtype_val)
    hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
  map_add' u v := by
    ext x
    change (∑ i, (u i (x.val i) + v i (x.val i))) = _ + _
    rw [Finset.sum_add_distrib]
    rfl
  map_smul' a u := by
    ext x
    change (∑ i, a • u i (x.val i)) = _
    rw [← Finset.smul_sum]
    rfl

private def meanSum (n : ℕ) (ν : Measure Point) [IsProbabilityMeasure ν] :
    (Fin n → Test) →ₗ[ℝ] ℝ where
  toFun w := ∫ x, (∑ i, w i) x ∂ν
  map_add' u v := by
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    exact integral_add ((∑ i, u i).integrable ν) ((∑ i, v i).integrable ν)
  map_smul' a u := by
    simp only [Pi.smul_apply,← Finset.smul_sum]
    exact integral_smul a _

private lemma rotate_tests [NeZero n] [CompactSpace (slice n S)]
    (w : Fin n → Test) (hw : ∀ x, 0 ≤ testSum n S w x) :
    BalancedTest n S (∑ i, w i : Test) := by
  intro x hx hz
  have h (k : Fin n) : 0 ≤ ∑ i, w i (x (i+k)) :=
    hw ⟨fun i => x (i+k),fun _ => hx _,(Equiv.sum_comp (Equiv.addRight k) x).trans hz⟩
  have ht := Finset.sum_nonneg (s := Finset.univ) (fun k _ => h k)
  rw [Finset.sum_comm] at ht
  have he (i : Fin n) : (∑ k, w i (x (i+k))) = ∑ k, w i (x k) :=
    Equiv.sum_comp (Equiv.addLeft i) (fun k => w i (x k))
  simp only [he] at ht
  simp only [BoundedContinuousFunction.sum_apply]
  rw [Finset.sum_comm]
  exact ht

private lemma one_test [CompactSpace (slice n S)] (i : Fin n) (f : Test)
    (x : slice n S) : testSum n S (Pi.single i f) x = f (x.val i) := by
  change ∑ j, (Pi.single i f : Fin n → Test) j (x.val j) = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) _]
  · rw [Pi.single_eq_same]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji]
    rfl

/-- A simultaneous construction, with the zero-sum slice fixed in advance. -/
theorem joint_of_tests [IsProbabilityMeasure ν] (hn : 0 < n) (hc : IsCompact S)
    (h : ∀ f : Test, BalancedTest n S f → 0 ≤ ∫ x, f x ∂ν) : Joint n ν := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : CompactSpace (slice n S) := isCompact_iff_compactSpace.mp (slice_compact hc)
  have ht : ∀ w, (∀ x, 0 ≤ testSum n S w x) → 0 ≤ meanSum n ν w :=
    fun w hw => h _ (rotate_tests w hw)
  have hr : ∀ r : ℝ, ∃ w, ∀ x, testSum n S w x = r := by
    intro r
    exact ⟨Pi.single 0 (BoundedContinuousFunction.const Point r),fun x => one_test _ _ x⟩
  obtain ⟨ρ,hρ,hrep⟩ := positiveRepresentation (testSum n S) (meanSum n ν) ht hr
  let P : slice n S → Fin n → Point := Subtype.val
  have hp : Measurable P := measurable_subtype_coe
  have hm (i : Fin n) : (ρ.map P).map (fun x => x i) = ν := by
    rw [Measure.map_map (measurable_pi_apply i) hp]
    apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map ((measurable_pi_apply i).comp hp).aemeasurable
      f.continuous.aestronglyMeasurable]
    have he := hrep (Pi.single i f)
    simp only [one_test] at he
    change _ = ∫ x, (∑ j, (Pi.single i f : Fin n → Test) j) x ∂ν at he
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hji => Pi.single_eq_of_ne hji _),Pi.single_eq_same] at he
    exact he
  refine ⟨ρ.map P,⟨?_⟩,hm,?_⟩
  · have he := congrArg (fun μ : Measure Point => μ univ) (hm 0)
    simpa only [Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ,
      preimage_univ,measure_univ] using he
  · rw [ae_map_iff hp.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
    exact Filter.Eventually.of_forall (fun x => x.property.2)

/- Adapted from EmpiricalCoupling.mix_add and mix_all_of_window, with a fixed sum. -/
/-- Concatenation of two jointly sampled blocks. -/
theorem Joint.add {m : ℕ}
    (h : Joint n ν) (g : Joint m ν) :
    Joint (n+m) ν := by
  obtain ⟨μ, hp, hμ, hs⟩ := h
  obtain ⟨ρ, hq, hρ, ht⟩ := g
  let A : ((Fin n → Point) × (Fin m → Point)) → Fin (n+m) → Point :=
    fun z => Fin.append z.1 z.2
  have hA : Measurable A := by
    apply measurable_pi_lambda
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Function.comp_def, A, Fin.append_left] using (measurable_pi_apply j).comp
        (measurable_fst (α := Fin n → Point) (β := Fin m → Point))
    · simpa only [Function.comp_def, A, Fin.append_right] using (measurable_pi_apply j).comp
        (measurable_snd (α := Fin n → Point) (β := Fin m → Point))
  refine ⟨(μ.prod ρ).map A, Measure.isProbabilityMeasure_map hA.aemeasurable, ?_, ?_⟩
  · intro i
    rw [Measure.map_map (measurable_pi_apply i) hA]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_def, A, Fin.append_left]
      change Measure.map ((fun x => x j) ∘ Prod.fst) (μ.prod ρ) = ν
      rw [← Measure.map_map (measurable_pi_apply j) measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul, hμ]
    · simp only [Function.comp_def, A, Fin.append_right]
      change Measure.map ((fun x => x j) ∘ Prod.snd) (μ.prod ρ) = ν
      rw [← Measure.map_map (measurable_pi_apply j) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul, hρ]
  · rw [ae_map_iff hA.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_snd.ae ht] with z hz hz'
    simp only [A, Fin.sum_univ_add, Fin.append_left, Fin.append_right, hz, hz', zero_add]

theorem joint_all_of_window {b : ℕ} (hb : 0 < b)
    (h : ∀ n, b ≤ n → n < 2*b → Joint n ν) :
    ∀ n, b ≤ n → Joint n ν := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n < 2*b
    · exact h n hn hsmall
    · have h₁ := h b le_rfl (by omega)
      have h₂ := ih (n-b) (by omega) (by omega)
      simpa only [Nat.add_sub_of_le hn] using Joint.add h₁ h₂

end Reserve4
