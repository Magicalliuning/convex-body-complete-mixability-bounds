import PContact

/-! The compact dual criterion in PentagonDual with a general supported marginal. -/
noncomputable section
open MeasureTheory Set CompactlySupported
namespace PentMix.Table.Nine
open PentMix.Dual

variable {P : Set E} {ν : Measure E} {s : E} {n : ℕ}

def Pass (ν : Measure E) (n : ℕ) (P : Set E) (s : E) :=
  ∀ f : C(E,ℝ), (∀ x ∈ slice n P s, 0 ≤ ∑ i, f (x i)) → 0 ≤ ∫ x, f x ∂ν

lemma on_support [IsProbabilityMeasure ν] (hp : IsPentagon P) (hν : ∀ᵐ x ∂ν, x ∈ P)
    {F : Type} [NormedAddCommGroup F] {f : E → F} (hf : Continuous f) :
    Integrable f ν := by
  have hi : Integrable f (ν.restrict P) := hf.continuousOn.integrableOn_compact hp.1
  rwa [Measure.restrict_eq_self_of_ae_mem hν] at hi

lemma positive_family [NeZero n] (hint : ∀ f : C(E, ℝ), Integrable f ν)
    (hs : Pass ν n P s) (f : Tests n)
    (hf : ∀ t : slice n P s, 0 ≤ ∑ i, f i (t.val i)) :
    0 ≤ intSum n ν hint f := by
  have h : 0 ≤ ∫ x, (∑ i, f i) x ∂ν := by
    apply hs
    intro x hx
    simp only [ContinuousMap.sum_apply]
    rw [Finset.sum_comm]
    have he (i : Fin n) : (∑ j, f i (x j)) = ∑ j, f i (x (i+j)) :=
      (Equiv.sum_comp (Equiv.addLeft i) (fun j => f i (x j))).symm
    simp_rw [he]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun j _ => hf ⟨fun i => x (i+j), ?_, ?_⟩
    · exact fun i => hx.1 _
    · exact (Equiv.sum_comp (Equiv.addRight j) x).trans hx.2
  simp only [ContinuousMap.sum_apply] at h
  rw [integral_finsetSum _ (fun i _ => hint (f i))] at h
  exact h

theorem joint_of_pass [NeZero n] [IsProbabilityMeasure ν]
    (hP : IsPentagon P) (hs : Pass ν n P s)
    (hint : ∀ f : C(E, ℝ), Integrable f ν) :
    ∃ μ : Measure (Fin n → E), IsProbabilityMeasure μ ∧
      (∀ i : Fin n, μ.map (fun x => x i) = ν) ∧ ∀ᵐ x ∂μ, ∑ i, x i = s := by
  let _ : CompactSpace (slice n P s) := isCompact_iff_compactSpace.mp (compactSlice hP.1)
  have hc : ∀ r : ℝ, ∃ f, ∀ t, evalSum n P s f t = r := by
    intro r
    refine ⟨oneTest 0 (ContinuousMap.const _ r), fun t => ?_⟩
    exact oneTest_sum 0 (ContinuousMap.const _ r) t.val
  obtain ⟨ρ, hρ, hrepr⟩ := positiveRepresentation (evalSum n P s)
    (intSum n ν hint) (positive_family hint hs) hc
  let p : slice n P s → (Fin n → E) := Subtype.val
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

end PentMix.Table.Nine
