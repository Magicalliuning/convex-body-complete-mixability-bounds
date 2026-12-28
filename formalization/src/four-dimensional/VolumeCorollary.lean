import Mixture

/-! Split the raw volume measure before normalizing. In the null-shell case
the two uniform laws agree; in the other case the shell itself is centred. -/
noncomputable section
open Set MeasureTheory FinanceSym3 Pointwise
namespace Reserve4

variable {C K : Set Point}

private lemma center_raw (hC : IsConvexBody C) (hz : (∫ x, x ∂uniformOn C) = 0) :
    (∫ x, x ∂volume.restrict C) = 0 := by
  have hc := ENNReal.toReal_pos (volume_ne_zero hC) hC.1.measure_ne_top
  rw [uniformOn,integral_smul_measure,ENNReal.toReal_inv] at hz
  have h := congrArg (fun y : Point => (volume C).toReal • y) hz
  simpa only [smul_smul,mul_inv_cancel₀ hc.ne',one_smul,smul_zero] using h

private lemma shell_center (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hK : IsConvexBody K) (hz : (∫ x, x ∂uniformOn K) = 0) (hsub : C ⊆ K)
    (he : volume.restrict K = volume.restrict C + volume.restrict (K \ C)) :
    (∫ x, x ∂uniformOn (K \ C)) = 0 := by
  let _ : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.1.measure_lt_top⟩
  have hi : Integrable (fun x => x) (volume.restrict K) :=
    compact_integrable hK.1 (ae_restrict_mem hK.1.measurableSet) continuous_id
  have h := center_raw hK hz
  rw [he,integral_add_measure (hi.mono_measure (Measure.restrict_mono_set volume hsub))
    (hi.mono_measure (Measure.restrict_mono_set volume sdiff_subset)),
    center_raw hC (uniform_center hC hs),zero_add] at h
  rw [uniformOn,integral_smul_measure,h,smul_zero]

private lemma ratio_bound (hC : IsConvexBody C) (hK : IsConvexBody K)
    (hvol : 375000 * volume K ≤ 375001 * volume C)
    (he : (volume K).toReal = (volume C).toReal + (volume (K \ C)).toReal) :
    (volume (K \ C)).toReal / (volume C).toReal ≤ 1/375000 := by
  have hct : volume C ≠ ⊤ := hC.1.measure_ne_top
  have hkt : volume K ≠ ⊤ := hK.1.measure_ne_top
  have h := (ENNReal.toReal_le_toReal
    (by finiteness : 375000 * volume K ≠ ⊤)
    (by finiteness : 375001 * volume C ≠ ⊤)).mpr hvol
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,he] at h
  norm_num at h
  rw [div_le_iff₀ (ENNReal.toReal_pos (volume_ne_zero hC) hct)]
  linarith only [h]

private lemma ratio_cancel {a b : ENNReal} (ha : a ≠ 0) (hat : a ≠ ⊤) (hb : b ≠ 0) (hbt : b ≠ ⊤) :
    ENNReal.ofReal (a.toReal/b.toReal) * a⁻¹ = b⁻¹ := by
  rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hb hbt),ENNReal.ofReal_toReal hat,
    ENNReal.ofReal_toReal hbt,div_eq_mul_inv,mul_comm a,mul_assoc,ENNReal.mul_inv_cancel ha hat,
    mul_one]

/-- The shell need not be a convex body. -/
private lemma shell_identity (hC : IsConvexBody C) (hK : IsConvexBody K)
    (hD : volume (K \ C) ≠ 0) (hDt : volume (K \ C) ≠ ⊤)
    (he : volume.restrict K = volume.restrict C + volume.restrict (K \ C))
    (hv : (volume K).toReal = (volume C).toReal + (volume (K \ C)).toReal) :
    let p := (volume (K \ C)).toReal / (volume C).toReal
    ENNReal.ofReal (1/(1+p)) • (uniformOn C + ENNReal.ofReal p • uniformOn (K \ C))
      = uniformOn K := by
  intro p
  have hc := ENNReal.toReal_pos (volume_ne_zero hC) hC.1.measure_ne_top
  have hd := ENNReal.toReal_pos hD hDt
  have hr : 1/(1+p) = (volume C).toReal / (volume K).toReal := by
    unfold p
    rw [hv]
    field_simp
  rw [uniformOn,uniformOn,uniformOn,smul_smul,ratio_cancel hD hDt (volume_ne_zero hC) hC.1.measure_ne_top,
    ← smul_add,← he,smul_smul,hr,ratio_cancel (volume_ne_zero hC) hC.1.measure_ne_top
      (volume_ne_zero hK) hK.1.measure_ne_top]

/-- No symmetry is assumed of the outer body. -/
theorem fourDimensionalVolume (C : Set Point) (hC : IsConvexBody C)
    (hs : ∀ x, x ∈ C ↔ -x ∈ C) (K : Set Point) (hK : IsConvexBody K)
    (hz : (∫ x, x ∂uniformOn K) = 0) (hsub : C ⊆ K) (hout : K ⊆ (11/10 : ℝ) • C)
    (hvol : 375000 * volume K ≤ 375001 * volume C) (n : ℕ) (hn : 5 ≤ n) :
    ∃ π : Measure (Fin n → Point), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun x => x i) = uniformOn K) ∧ ∀ᵐ x ∂π, ∑ i, x i = 0 := by
  have hDmeas : MeasurableSet (K \ C) := hK.1.measurableSet.inter hC.1.measurableSet.compl
  have hDt : volume (K \ C) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono sdiff_subset) hK.1.measure_lt_top)
  have he : volume.restrict K = volume.restrict C + volume.restrict (K \ C) := by
    rw [← Measure.restrict_union disjoint_sdiff_right hDmeas,union_sdiff_cancel hsub]
  have hv : volume K = volume C + volume (K \ C) := by
    rw [← measure_union disjoint_sdiff_right hDmeas,union_sdiff_cancel hsub]
  by_cases hD : volume (K \ C) = 0
  · rw [Measure.restrict_eq_zero.mpr hD,add_zero] at he
    rw [hD,add_zero] at hv
    have hu : uniformOn K = uniformOn C := by rw [uniformOn,uniformOn,he,hv]
    rw [hu]
    exact FinanceSharp.all_counts hC hs n (by omega)
  have hvr := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_add hC.1.measure_ne_top hDt] at hvr
  have hprob : IsProbabilityMeasure (uniformOn (K \ C)) := by
    constructor
    rw [uniformOn,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
      ENNReal.inv_mul_cancel hD hDt]
  have hsupport : ∀ᵐ x ∂uniformOn (K \ C), x ∈ (11/10 : ℝ) • C := by
    apply Measure.smul_absolutelyContinuous.ae_le
    exact (ae_restrict_mem hDmeas).mono fun _ hx => hout hx.1
  have h := symmetricCoreMixture C hC hs _ (by positivity)
    (ratio_bound hC hK hvol hvr) (uniformOn (K \ C)) hsupport
    (shell_center hC hs hK hz hsub he) n hn
  rw [shell_identity hC hK hD hDt he hvr] at h
  exact h

end Reserve4
