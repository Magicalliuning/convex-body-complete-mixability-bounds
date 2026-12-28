import RestSpec
import TestDual

/-! Extend the local project's three-point dual argument
(finance_sym3/FinanceSolution.lean, lines 90-232) to arbitrary positive
lengths. The functional representation itself is imported from the
companion package's TestDual.lean. -/
noncomputable section
open MeasureTheory Set CompactlySupported
namespace RegularMix.Many

variable {n : ℕ}

def SingleTest (n : ℕ) (K : Set E) (ν : Measure E) : Prop :=
  ∀ f : C(E, ℝ), (∀ x : Fin n → E, (∀ i, x i ∈ K) → ∑ i, x i = 0 →
    0 ≤ ∑ i, f (x i)) → 0 ≤ ∫ x, f x ∂ν

def tuples (n : ℕ) (K : Set E) : Set (Fin n → E) :=
  {x | (∀ i, x i ∈ K) ∧ ∑ i, x i = 0}

lemma compactTuples (n : ℕ) {K : Set E} (hK : IsCompact K) :
    IsCompact (tuples n K) := by
  have hc : Continuous (fun x : Fin n → E => ∑ i, x i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  exact (isCompact_pi_infinite fun _ : Fin n => hK).inter_right
    (isClosed_eq hc continuous_const)

abbrev Tests (n : ℕ) := Fin n → C(E, ℝ)

def evalSum (K : Set E) [CompactSpace (tuples n K)] :
    Tests n →ₗ[ℝ] C_c(tuples n K, ℝ) where
  toFun f := {
    toFun := fun t => ∑ i, f i (t.val i)
    continuous_toFun := continuous_finsetSum _ fun i _ =>
      (map_continuous (f i)).comp ((continuous_apply i).comp continuous_subtype_val)
    hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
  map_add' f g := by
    ext t
    change (∑ i, (f i (t.val i) + g i (t.val i))) =
      (∑ i, f i (t.val i)) + ∑ i, g i (t.val i)
    exact Finset.sum_add_distrib
  map_smul' r f := by
    ext t
    change (∑ i, r • f i (t.val i)) = r • ∑ i, f i (t.val i)
    exact (Finset.smul_sum ..).symm

def intSum (ν : Measure E) (hint : ∀ f : C(E, ℝ), Integrable f ν) :
    Tests n →ₗ[ℝ] ℝ where
  toFun f := ∑ i, ∫ x, f i x ∂ν
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => integral_add (hint (f i)) (hint (g i))
  map_smul' r f := by
    change (∑ i, ∫ x, r • f i x ∂ν) = r • ∑ i, ∫ x, f i x ∂ν
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => integral_smul _ _

def oneTest (i : Fin n) (f : C(E, ℝ)) : Tests n := fun j => if i = j then f else 0

lemma oneTest_sum (i : Fin n) (f : C(E, ℝ)) (x : Fin n → E) :
    (∑ j, oneTest i f j (x j)) = f (x i) := by
  rw [Finset.sum_eq_single i]
  · simp [oneTest]
  · intro b _ hb
    simp [oneTest, Ne.symm hb]
  · simp

lemma oneTest_integral {ν : Measure E} (hint : ∀ f : C(E, ℝ), Integrable f ν)
    (i : Fin n) (f : C(E, ℝ)) : intSum ν hint (oneTest i f) = ∫ x, f x ∂ν := by
  change (∑ j, ∫ x, oneTest i f j x ∂ν) = _
  rw [Finset.sum_eq_single i]
  · simp [oneTest]
  · intro b _ hb
    simp [oneTest, Ne.symm hb]
  · simp

lemma family_nonneg [NeZero n] {K : Set E} {ν : Measure E}
    (hint : ∀ f : C(E, ℝ), Integrable f ν) (hs : SingleTest n K ν)
    (f : Tests n) (hf : ∀ t : tuples n K, 0 ≤ ∑ i, f i (t.val i)) :
    0 ≤ intSum ν hint f := by
  have h := hs (∑ i, f i) (by
    intro x hx hz
    have cyc (r : Fin n) : 0 ≤ ∑ i, f i (x (i + r)) := by
      have he : ∑ i, x (i + r) = 0 := (Equiv.sum_comp (Equiv.addRight r) x).trans hz
      exact hf ⟨fun i => x (i + r), fun _ => hx _, he⟩
    have ha := Finset.sum_nonneg (s := Finset.univ) fun i _ => cyc i
    rw [Finset.sum_comm] at ha
    simp only [ContinuousMap.sum_apply]
    rw [Finset.sum_comm]
    exact le_trans ha (le_of_eq (Finset.sum_congr rfl fun i _ =>
      Equiv.sum_comp (Equiv.addLeft i) (fun j => f i (x j)))))
  simp only [ContinuousMap.sum_apply] at h
  rw [integral_finsetSum _ (fun i _ => hint (f i))] at h
  exact h

theorem joint_of_test [NeZero n] {K : Set E} (hK : IsCompact K) (hok : AreaOK K)
    (hs : SingleTest n K (uniformOn K)) : Joint K n 0 := by
  let ν := uniformOn K
  have hint (f : C(E, ℝ)) : Integrable f ν :=
    ((map_continuous f).continuousOn.integrableOn_compact hK).integrable.smul_measure
      (ENNReal.inv_ne_top.mpr hok.2.1.ne')
  have hprobU : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = uniformOn K from rfl, uniformOn, Measure.smul_apply,
      Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel hok.2.1.ne' hok.2.2.ne]
  let _ : CompactSpace (tuples n K) := isCompact_iff_compactSpace.mp (compactTuples n hK)
  have hc : ∀ r : ℝ, ∃ f, ∀ t, (evalSum (n := n) K) f t = r := by
    intro r
    refine ⟨oneTest (0 : Fin n) (ContinuousMap.const _ r), fun t => ?_⟩
    exact oneTest_sum (0 : Fin n) (ContinuousMap.const _ r) t.val
  obtain ⟨ρ, hρ, hrepr⟩ := Dual.positiveRepresentation (evalSum (n := n) K) (intSum ν hint)
    (family_nonneg hint hs) hc
  let p : tuples n K → (Fin n → E) := Subtype.val
  have hp : Measurable p := measurable_subtype_coe
  have hm (i : Fin n) : (ρ.map p).map (fun x => x i) = ν := by
    rw [Measure.map_map (measurable_pi_apply i) hp]
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    rw [integral_map ((measurable_pi_apply i).comp hp).aemeasurable
      (map_continuous f).aestronglyMeasurable]
    have h := hrepr (oneTest i f.toContinuousMap)
    rw [oneTest_integral] at h
    refine Eq.trans ?_ h
    exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
      (oneTest_sum i f.toContinuousMap t.val).symm)
  have hprob : IsProbabilityMeasure (ρ.map p) := by
    refine ⟨?_⟩
    have h := congrArg (fun μ : Measure E => μ Set.univ) (hm 0)
    simpa only [Measure.map_apply (measurable_pi_apply (0 : Fin n)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ] using h
  refine ⟨ρ.map p, hprob, hm, ?_⟩
  have cont : Continuous (fun x : Fin n → E => ∑ i, x i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  rw [ae_map_iff hp.aemeasurable (isClosed_eq cont continuous_const).measurableSet]
  exact Filter.Eventually.of_forall fun t => t.property.2

end RegularMix.Many
end
