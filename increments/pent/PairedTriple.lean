import PContact

/-! Duality for two entries with a prescribed sum depending on a third entry.
The compact representation and coordinate tests are reused from PentagonDual. -/
noncomputable section
open MeasureTheory Set CompactlySupported
namespace PentMix.Replace
open PentMix.Dual

variable {P : Set E} {b : E → E}

def relation (P : Set E) (b : E → E) : Set (Fin 3 → E) :=
  {x | (∀ i, x i ∈ P) ∧ x 0 + x 1 = b (x 2)}

def Law (P : Set E) (b : E → E) : Prop :=
  ∃ μ : Measure (Fin 3 → E), IsProbabilityMeasure μ ∧
    (∀ i, μ.map (fun x => x i) = uniformOn P) ∧
    ∀ᵐ x ∂μ, x 0 + x 1 = b (x 2)

def Bound (P : Set E) (b : E → E) : Prop :=
  ∀ f h : C(E, ℝ),
    (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x + y = b z → 0 ≤ f x + f y + h z) →
    0 ≤ 2 * (∫ x, f x ∂uniformOn P) + ∫ x, h x ∂uniformOn P

lemma compact_relation (hp : IsCompact P) (hb : Continuous b) :
    IsCompact (relation P b) :=
  (isCompact_pi_infinite fun _ : Fin 3 => hp).inter_right
    (isClosed_eq ((continuous_apply 0).add (continuous_apply 1)) (hb.comp (continuous_apply 2)))

private def eval (P : Set E) (b : E → E) [CompactSpace (relation P b)] :
    Tests 3 →ₗ[ℝ] C_c(relation P b, ℝ) where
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

lemma family (hc : Bound P b) (hi : ∀ f : C(E, ℝ), Integrable f (uniformOn P))
    (F : Tests 3) (h : ∀ t : relation P b, 0 ≤ ∑ i, F i (t.val i)) :
    0 ≤ intSum 3 (uniformOn P) hi F := by
  have hh := hc (F 0 + F 1) (F 2 + F 2) (by
    intro x hx y hy z hz he
    have ha : ![x,y,z] ∈ relation P b :=
      ⟨by intro i;fin_cases i <;> assumption,he⟩
    have hb : ![y,x,z] ∈ relation P b :=
      ⟨by intro i;fin_cases i <;> assumption,(add_comm y x).trans he⟩
    have h₁ := h ⟨_,ha⟩
    have h₂ := h ⟨_,hb⟩
    change 0 ≤ ∑ i, F i (![x,y,z] i) at h₁
    change 0 ≤ ∑ i, F i (![y,x,z] i) at h₂
    rw [Fin.sum_univ_three] at h₁ h₂
    change 0 ≤ F 0 x + F 1 y + F 2 z at h₁
    change 0 ≤ F 0 y + F 1 x + F 2 z at h₂
    simp only [ContinuousMap.add_apply]
    linarith only [h₁,h₂])
  simp only [ContinuousMap.add_apply] at hh
  rw [integral_add (hi _) (hi _),integral_add (hi _) (hi _)] at hh
  change 0 ≤ ∑ i, ∫ x, F i x ∂uniformOn P
  rw [Fin.sum_univ_three]
  linarith only [hh]

theorem Bound.law (hc : Bound P b) (hp : IsPentagon P) (hb : Continuous b) : Law P b := by
  let _ : CompactSpace (relation P b) :=
    isCompact_iff_compactSpace.mp (compact_relation hp.1 hb)
  have hi : ∀ f : C(E, ℝ), Integrable f (uniformOn P) :=
    fun f => integrable_unif hp (map_continuous f)
  have hconst : ∀ r : ℝ, ∃ f, ∀ t, eval P b f t = r := by
    intro r
    refine ⟨oneTest 0 (ContinuousMap.const _ r), fun t => ?_⟩
    exact oneTest_sum 0 (ContinuousMap.const _ r) t.val
  obtain ⟨ρ,hρ,hrepr⟩ := positiveRepresentation (eval P b)
    (intSum 3 (uniformOn P) hi) (family hc hi) hconst
  let p : relation P b → (Fin 3 → E) := Subtype.val
  have hmp : Measurable p := measurable_subtype_coe
  have hu := uniform_probability hp
  have hm (i : Fin 3) : (ρ.map p).map (fun x => x i) = uniformOn P := by
    rw [Measure.map_map (measurable_pi_apply i) hmp]
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    rw [integral_map ((measurable_pi_apply i).comp hmp).aemeasurable
      (map_continuous f).aestronglyMeasurable]
    have h := hrepr (oneTest i f.toContinuousMap)
    rw [oneTest_integral] at h
    refine Eq.trans ?_ h
    exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
      (oneTest_sum i f.toContinuousMap t.val).symm)
  have hprob : IsProbabilityMeasure (ρ.map p) := by
    refine ⟨?_⟩
    have h := congrArg (fun μ : Measure E => μ Set.univ) (hm 0)
    simpa only [Measure.map_apply (measurable_pi_apply (0 : Fin 3)) MeasurableSet.univ,
      Set.preimage_univ,measure_univ] using h
  refine ⟨ρ.map p,hprob,hm,?_⟩
  have hm' : MeasurableSet {x : Fin 3 → E | x 0 + x 1 = b (x 2)} :=
    (isClosed_eq ((continuous_apply 0).add (continuous_apply 1))
      (hb.comp (continuous_apply 2))).measurableSet
  rw [ae_map_iff hmp.aemeasurable hm']
  exact Filter.Eventually.of_forall fun x => x.property.2

lemma Law.bound (h : Law P b) (hp : IsPentagon P) : Bound P b := by
  obtain ⟨μ,_,hm,hs⟩ := h
  intro f k ht
  have hmem : ∀ᵐ x ∂μ, ∀ i, x i ∈ P := by
    refine ae_all_iff.mpr fun i => ae_of_ae_map (measurable_pi_apply i).aemeasurable ?_
    rw [hm]
    exact Pair.uniform_ae hp
  have hpos : 0 ≤ ∫ x, f (x 0) + f (x 1) + k (x 2) ∂μ :=
    integral_nonneg_of_ae ((hmem.and hs).mono fun x hx =>
      ht _ (hx.1 0) _ (hx.1 1) _ (hx.1 2) hx.2)
  have hi (g : C(E, ℝ)) (i : Fin 3) : Integrable (fun x => g (x i)) μ := by
    have hh : Integrable g (μ.map (fun x => x i)) := by
      rw [hm]
      exact integrable_unif hp (map_continuous g)
    exact (integrable_map_measure hh.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).mp hh
  have he (g : C(E, ℝ)) (i : Fin 3) : (∫ x, g (x i) ∂μ) = ∫ y, g y ∂uniformOn P := by
    rw [← hm i]
    exact (integral_map (μ:=μ) (φ:=fun x => x i) (f:=g)
      (measurable_pi_apply i).aemeasurable (map_continuous g).aestronglyMeasurable).symm
  have hs₀ : Integrable (fun x => f (x 0) + f (x 1)) μ := (hi f 0).add (hi f 1)
  rw [integral_add hs₀ (hi k 2),
    integral_add (hi f 0) (hi f 1),he,he,he] at hpos
  linarith only [hpos]

theorem dual (hp : IsPentagon P) (hb : Continuous b) : Law P b ↔ Bound P b :=
  ⟨fun h => h.bound hp,fun h => h.law hp hb⟩

def back (P : Set E) (z : E) := (3:ℕ) • centroid P - z
def forward (P : Set E) (z : E) := z + centroid P

theorem back_iff (hp : IsPentagon P) : Law P (back P) ↔ Published P 3 := by
  rw [published_iff hp]
  constructor
  · rintro ⟨μ,hμ,hm,hs⟩
    refine ⟨μ,hμ,hm,hs.mono fun x hx => ?_⟩
    rw [Fin.sum_univ_three]
    exact eq_sub_iff_add_eq.mp hx
  · rintro ⟨μ,hμ,hm,hs⟩
    refine ⟨μ,hμ,hm,hs.mono fun x hx => ?_⟩
    rw [Fin.sum_univ_three] at hx
    exact eq_sub_iff_add_eq.mpr hx

end PentMix.Replace
