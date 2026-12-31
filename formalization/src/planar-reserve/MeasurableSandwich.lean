import DominatedLaw

/- Restriction is a Borel measure even for a set in the volume completion.
   Null measurability is used for the almost-sure membership statement.
   Fixing a positive budget avoids any division by the shell area. -/
noncomputable section
open Set MeasureTheory FinanceSym3 OddCritical Pointwise
namespace PlanarReserve

variable {C K : Set E} {p a : ℝ}

theorem volume_domination (hC : IsConvexBody C) (hk : volume K ≠ ⊤)
    (hsub : C ⊆ K) (hp : 0 < p) (harea : volume.real K ≤ (1+p)*volume.real C) :
    uniformOn C ≤ ENNReal.ofReal (1+p) • uniformOn K := by
  have hc := volume_ne_zero hC
  have hct := hC.1.measure_ne_top (μ := (volume : Measure E))
  have h₀ : volume K ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hc).trans_le (measure_mono hsub))
  have ha : volume K ≤ ENNReal.ofReal (1+p) * volume C := by
    apply (ENNReal.toReal_le_toReal hk (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hct)).mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    exact harea
  have hi : (volume C)⁻¹ ≤ ENNReal.ofReal (1+p) * (volume K)⁻¹ := by
    apply (ENNReal.mul_le_mul_iff_left h₀ hk).mp
    rw [mul_assoc,ENNReal.inv_mul_cancel h₀ hk,mul_one,ENNReal.inv_mul_le_iff hc hct,mul_comm]
    exact ha
  rw [uniformOn,uniformOn,smul_smul]
  apply (scale_mono (Measure.restrict_mono_set volume hsub) _).trans
  apply Measure.le_iff.mpr
  intro s _
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_left hi _

theorem volume_joint (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (ha : 1 ≤ a) (ha' : a < 2) (hp : 0 < p) (hp' : p ≤ 25*(1-a/2)^2/3026)
    (hK : NullMeasurableSet K volume) (hb : Bornology.IsBounded K)
    (hz : (∫ x, x ∂uniformOn K) = 0) (hsub : C ⊆ K) (hout : K ⊆ a • C)
    (harea : volume.real K ≤ (1+p)*volume.real C) (n : ℕ) (hn : 3 ≤ n) :
    Joint n (uniformOn K) := by
  have hk : volume K ≠ ⊤ := hb.measure_lt_top.ne
  have h₀ : volume K ≠ 0 :=
    ne_of_gt ((pos_iff_ne_zero.mpr (volume_ne_zero hC)).trans_le (measure_mono hsub))
  have hprob : IsProbabilityMeasure (uniformOn K) := by
    constructor
    rw [uniformOn,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
      ENNReal.inv_mul_cancel h₀ hk]
  have hmem : ∀ᵐ x ∂uniformOn K, x ∈ a • C :=
    Measure.ae_smul_measure ((ae_restrict_mem₀ hK).mono fun _ hx => hout hx) _
  exact joint_of_domination hC hs ha ha' hmem hz hp hp'
    (volume_domination hC hk hsub hp harea) n hn

theorem scaled_area (a : ℝ) (S : Set E) : volume.real (a • S) = a^2 * volume.real S := by
  rw [measureReal_def,Measure.addHaar_smul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  simp only [E,finrank_euclideanSpace_fin,abs_of_nonneg (sq_nonneg a),measureReal_def]

theorem measurableSandwich (C : Set E) (hC : IsConvexBody C)
    (hs : ∀ x, x ∈ C ↔ -x ∈ C) (K : Set E)
    (hK : NullMeasurableSet K volume) (hb : Bornology.IsBounded K)
    (hz : (∫ x, x ∂uniformOn K) = 0)
    (hsub : C ⊆ K) (hout : K ⊆ (1001/1000:ℝ) • C) (n : ℕ) (hn : 3 ≤ n) :
    ∃ π : Measure (Fin n → E), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun v => v i) = uniformOn K) ∧ ∀ᵐ v ∂π, ∑ i, v i = 0 := by
  apply volume_joint hC hs (by norm_num : (1:ℝ) ≤ 1001/1000) (by norm_num)
    (by norm_num : (0:ℝ) < 2001/1000000) (by norm_num) hK hb hz hsub hout _ n hn
  have h := measureReal_mono (μ := volume) hout (hC.1.smul _).measure_ne_top
  rw [scaled_area,show (1001/1000:ℝ)^2 = 1+2001/1000000 by norm_num] at h
  exact h

end PlanarReserve
