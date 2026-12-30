import QuadSupport

/- Liuning Peng (Magicalliuning), with AI assistance.
Measure and affine-image interface selected from SectionVolume, PyramidGeometry
and Closure at the same public revision as QuadSupport.
https://github.com/Magicalliuning/math-research-supplements/tree/7321f2e5e1cc30a63c5a3e77cd8847db32f04a6c/increments/geom/src
-/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Wang

def uniform {X : Type} [MeasurableSpace X] (M : Measure X) (K : Set X) :=
  (M K)⁻¹ • M.restrict K

lemma uniform_unique {X : Type} [MeasurableSpace X] {M μ : Measure X}
    {K : Set X} [h : IsProbabilityMeasure μ] {a : ℝ≥0∞}
    (he : μ = a • M.restrict K) : μ = uniform M K := by
  have hn := h.measure_univ
  rw [he, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ] at hn
  rw [he, ENNReal.eq_inv_of_mul_eq_one_left hn]
  rfl

section
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Set E} {A : Set G}

def Body (K : Set E) : Prop := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

lemma Body.image (h : Body K) (e : E ≃L[ℝ] G) : Body (e '' K) := by
  refine ⟨h.1.image e.continuous,h.2.1.linear_image e.toLinearEquiv.toLinearMap,?_⟩
  change (interior (e.toHomeomorph '' K)).Nonempty
  rw [← e.toHomeomorph.image_interior]
  exact h.2.2.image _
end

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ G]
    {M : Measure E} [M.IsAddHaarMeasure] {N : Measure G} [N.IsAddHaarMeasure]
    {K : Set E} {A : Set G}

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] [BorelSpace E] in
theorem Body.prob (h : Body K) (M : Measure E) [M.IsAddHaarMeasure] :
    IsProbabilityMeasure (uniform M K) := by
  have h0 : M K ≠ 0 := ne_of_gt ((isOpen_interior.measure_pos M h.2.2).trans_le
    (measure_mono interior_subset))
  constructor
  simp only [uniform, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel h0 h.1.measure_lt_top.ne]

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] in
lemma uniform_image (h : Body K) (M : Measure E) [M.IsAddHaarMeasure]
    (N : Measure G) [N.IsAddHaarMeasure] (e : E ≃L[ℝ] G) :
    (uniform M K).map e = uniform N (e '' K) := by
  have hp : Tendsto e (cocompact E) (cocompact G) := by
    intro s hs
    obtain ⟨C,hC,hsub⟩ := mem_cocompact.mp hs
    refine mem_cocompact.mpr ⟨e.symm '' C,hC.image e.symm.continuous,?_⟩
    intro x hx
    exact hsub (fun he => hx ⟨e x,he,e.symm_apply_apply x⟩)
  have hH : (M.map e).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map M e.toLinearEquiv.toAddEquiv.toAddMonoidHom
      e.continuous e.surjective hp
  let a : ℝ≥0∞ := ↑((M.map e).addHaarScalarFactor N)
  have he : M.map e = a • N := Measure.isAddLeftInvariant_eq_smul (M.map e) N
  have := h.prob M
  have : IsProbabilityMeasure ((uniform M K).map e) :=
    Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable
  have hr : (M.restrict K).map e = (M.map e).restrict (e '' K) := by
    rw [Measure.restrict_map e.continuous.measurable (h.1.image e.continuous).measurableSet,
      preimage_image_eq K e.injective]
  apply uniform_unique (a := (M K)⁻¹ * a)
  rw [uniform, Measure.map_smul, hr, he, Measure.restrict_smul, smul_smul]

end Wang
