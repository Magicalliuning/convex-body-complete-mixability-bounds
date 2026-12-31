import RimBranches

/- The two sheets and the input region have equal volume and are pairwise
   disjoint. Equality of the total mass supplies coverage up to a null set. -/
noncomputable section
open Set MeasureTheory Filter
namespace GaugePlane.Rim

variable {p : V → ℝ} {P : Polygon p}

theorem sheet_pres (s : Bool) (i : Tag P) :
    MeasurePreserving (branch s i) (volume.restrict (cell i)) (volume.restrict (sheet s i)) := by
  have h := (branch_pres s i).restrict_preimage (sheet_meas s i)
  have e : branch s i ⁻¹' sheet s i = cell i :=
    preimage_image_eq _ (branch_embed s i).injective
  rw [e] at h
  exact h

theorem sheet_vol (s : Bool) (i : Tag P) : volume (sheet s i) = volume (cell i) := by
  have h := (sheet_pres s i).measure_preimage MeasurableSet.univ.nullMeasurableSet
  simpa only [preimage_univ,Measure.restrict_apply_univ] using h.symm

theorem sheets_vol (P : Polygon p) (hs : ∀ x, p (-x) = p x) (s : Bool) :
    volume (sheets P s) = volume (roof p) := by
  rw [sheets,measure_iUnion (disjoint_images P s) (sheet_meas s),
    measure_congr (cells_ae P hs),measure_iUnion (cell_disjoint P) cell_meas]
  simp_rw [sheet_vol]

theorem disj_roof (P : Polygon p) (s : Bool) : Disjoint (roof p) (sheets P s) :=
  disjoint_left.mpr fun _ h h' => (sheets_out P s h').2 h

theorem disj_all (P : Polygon p) :
    Disjoint (roof p ∪ sheets P true) (sheets P false) :=
  disjoint_union_left.mpr ⟨disj_roof P false,between_images P⟩

theorem coverage (P : Polygon p) (hs : ∀ x, p (-x) = p x) :
    (roof p ∪ sheets P true ∪ sheets P false : Set State) =ᵐ[(volume : Measure State)] layer p := by
  apply ae_eq_of_subset_of_measure_ge _ _
    (((roof_meas P.geom).union (sheets_meas P true)).union (sheets_meas P false)).nullMeasurableSet
    (layer_fin P.geom)
  · exact union_subset (union_subset (roof_sub p) ((sheets_out P true).trans sdiff_subset))
      ((sheets_out P false).trans sdiff_subset)
  · rw [measure_union (disj_all P) (sheets_meas P false),
      measure_union (disj_roof P true) (sheets_meas P true),
      sheets_vol P hs true,sheets_vol P hs false,masses P.geom hs]

theorem int_box (hp : Shape p) {g : State → ℝ} (hg : Continuous g) :
    IntegrableOn g (box p 1) volume :=
  (hg.continuousOn.integrableOn_compact
    ((hp.sublevel 1).prod (isCompact_Icc (a := 0) (b := 1)))).mono_set
    (prod_mono_right Ioc_subset_Icc_self)

theorem cell_sub (i : Tag P) : cell i ⊆ box p 1 := by
  rintro _ ⟨_,_,h⟩
  exact (roof_sub _ h.above).1

theorem sheets_sub (P : Polygon p) (s : Bool) : sheets P s ⊆ box p 1 :=
  fun _ h => (sheets_out P s h).1.1

theorem roof_int (P : Polygon p) (hs : ∀ x, p (-x) = p x)
    {g : State → ℝ} (hg : Continuous g) :
    (∫ w in roof p, g w) = ∑ i : Tag P, ∫ w in cell i, g w := by
  rw [setIntegral_congr_set (cells_ae P hs)]
  exact integral_iUnion_fintype cell_meas (cell_disjoint P) fun i =>
    (int_box P.geom hg).mono_set (cell_sub i)

theorem sheets_int (P : Polygon p) (s : Bool) {g : State → ℝ} (hg : Continuous g) :
    (∫ w in sheets P s, g w) = ∑ i : Tag P, ∫ w in cell i, g (branch s i w) := by
  rw [sheets,integral_iUnion_fintype (sheet_meas s) (disjoint_images P s)
    (fun i => (int_box P.geom hg).mono_set ((subset_iUnion (sheet s) i).trans (sheets_sub P s)))]
  exact Finset.sum_congr rfl fun i _ =>
    ((sheet_pres s i).integral_comp (branch_embed s i) g).symm

def TripleTest (C : Set V) (f : V → ℝ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x+y+z=0 → 0 ≤ f x + f y + f z

theorem cell_nonneg (i : Tag P) (hs : ∀ x, p (-x) = p x) {f : V → ℝ}
    (hc : Continuous f) (hf : TripleTest (body p) f) :
    0 ≤ (∫ w in cell i, f w.1) + (∫ w in cell i, f (branch true i w).1) +
      ∫ w in cell i, f (branch false i w).1 := by
  have hi : IntegrableOn (fun w : State => f w.1) (cell i) volume :=
    (int_box P.geom (hc.comp continuous_fst)).mono_set (cell_sub i)
  have hb (s : Bool) : IntegrableOn (fun w => f (branch s i w).1) (cell i) volume :=
    (int_box P.geom (hc.comp (branch s i).continuous_of_finiteDimensional.fst)).mono_set (cell_sub i)
  have hsum : IntegrableOn (fun w : State => f w.1 + f (branch true i w).1) (cell i) volume :=
    hi.add (hb true)
  rw [← integral_add hi (hb true),← integral_add hsum (hb false)]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (cell_meas i)] with w hw
  obtain ⟨y,z,h⟩ := hw
  change 0 ≤ f w.1 + f (left i w).1 + f (right i w).1
  rw [h.imageL,h.imageR]
  rw [← unit_eq hs] at hf
  exact hf _ (h.above.2.le.trans h.above.1.2) y (h.levL.le.trans h.above.1.2) z
    (h.levR.le.trans h.above.1.2) h.frame.sum

theorem poly_bound (P : Polygon p) (hs : ∀ x, p (-x) = p x) {f : V → ℝ}
    (hc : Continuous f) (hf : TripleTest (body p) f) :
    (∫ x, f ((1/2:ℝ) • x) ∂uniformOn (body p)) ≤ 8 * ∫ x, f x ∂uniformOn (body p) := by
  let g : State → ℝ := fun w => f w.1
  have hg : Continuous g := hc.comp continuous_fst
  have hi := int_box P.geom hg
  have h₀ := hi.mono_set ((roof_sub p).trans sdiff_subset)
  have h₁ := hi.mono_set (sheets_sub P true)
  have h₂ := hi.mono_set (sheets_sub P false)
  have h : 0 ≤ ∫ w in layer p, g w := by
    rw [setIntegral_congr_set (coverage P hs).symm,
      setIntegral_union (disj_all P) (sheets_meas P false) (h₀.union h₁) h₂,
      setIntegral_union (disj_roof P true) (sheets_meas P true) h₀ h₁,
      roof_int P hs hg,sheets_int P true hg,sheets_int P false hg,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun i _ => cell_nonneg i hs hc hf
  unfold g at h
  rw [layer_integral P.geom hs f hc] at h
  rw [uniformOn,integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [h]) ENNReal.toReal_nonneg

end GaugePlane.Rim
