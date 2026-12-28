import ZeroJoint

/-! Geometry and measure comparison for a translated half-size copy. -/
noncomputable section
open Set MeasureTheory FinanceSym3 Pointwise
namespace OddCritical

variable {d : ℕ} {C : Set (Point d)} {k : ℕ} {x u : Point d}

abbrev outer (C : Set (Point d)) := (11/10 : ℝ) • C

lemma core_zero (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C) : 0 ∈ C := by
  obtain ⟨y,hy⟩ := hC.2.2
  have hy' := interior_subset hy
  simpa using hC.2.1.midpoint_mem hy' ((hs y).mp hy')

lemma core_sub (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C) :
    C ⊆ outer C := by
  intro y hy
  refine ⟨(10/11 : ℝ) • y, hC.2.1.smul_mem_of_zero_mem (core_zero hC hs) hy
    ⟨by norm_num,by norm_num⟩,?_⟩
  change (11/10 : ℝ) • (10/11 : ℝ) • y = y
  rw [smul_smul,show (11/10 : ℝ)*(10/11) = 1 by norm_num,one_smul]

lemma outer_neg (hs : ∀ x, x ∈ C ↔ -x ∈ C) (hx : x ∈ outer C) : -x ∈ outer C := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact ⟨-z,(hs z).mp hz,smul_neg _ _⟩

lemma uniform_mem (hC : IsConvexBody C) : ∀ᵐ x ∂uniformOn C, x ∈ C := by
  apply Measure.smul_absolutelyContinuous.ae_le
  exact ae_restrict_mem hC.1.measurableSet

lemma uniform_neg (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C) :
    (uniformOn C).map Neg.neg = uniformOn C := by
  have ht : Neg.neg ⁻¹' C = C := Set.ext fun y => (hs y).symm
  have he := Measure.restrict_map (μ := (volume : Measure (Point d)))
    (measurable_neg : Measurable (Neg.neg : Point d → Point d)) hC.1.measurableSet
  rw [ht,Measure.map_neg_eq_self] at he
  rw [uniformOn,Measure.map_smul,← he]

lemma uniform_flip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    {g : Point d → E} (hg : Continuous g) :
    (∫ x, g (-x) ∂uniformOn C) = ∫ x, g x ∂uniformOn C := by
  rw [← integral_map (measurable_neg : Measurable (Neg.neg : Point d → Point d)).aemeasurable
    hg.aestronglyMeasurable,uniform_neg hC hs]

lemma uniform_center (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C) :
    (∫ x, x ∂uniformOn C) = 0 := by
  have h := uniform_flip hC hs (show Continuous (fun x : Point d => x) from continuous_id)
  rw [integral_neg] at h
  ext i
  have he := congrArg (fun v : Point d => v i) h
  change -((∫ x, x ∂uniformOn C) i) = (∫ x, x ∂uniformOn C) i at he
  change (∫ x, x ∂uniformOn C) i = 0
  linarith

def shift (k : ℕ) (x u : Point d) := (1/2 : ℝ) • u + (-(k : ℝ)⁻¹) • x

lemma shift_mem (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hk : 3 ≤ k) (hx : x ∈ outer C) (hu : u ∈ C) : shift k x u ∈ C := by
  obtain ⟨z,hz,rfl⟩ := hx
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0:ℝ) < k := by linarith
  have ht : (11/5 : ℝ)/(k:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_iff₀ hpos).mpr (by linarith)⟩
  have hneg := hC.2.1.smul_mem_of_zero_mem (core_zero hC hs) ((hs z).mp hz) ht
  convert hC.2.1 hu hneg (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) using 1
  unfold shift
  rw [div_eq_mul_inv (11/5 : ℝ) (k : ℝ)]
  module

lemma shift_volume (k : ℕ) (x : Point d) :
    (volume : Measure (Point d)).map (shift k x) = ENNReal.ofReal ((2 : ℝ)^d) • volume := by
  have hm : Measurable (shift k x) := by unfold shift; fun_prop
  ext s hs
  rw [Measure.map_apply hm hs,Measure.smul_apply,smul_eq_mul]
  change volume ((fun u : Point d => (1/2 : ℝ) • u) ⁻¹'
    ((fun y => y + (-(k : ℝ)⁻¹) • x) ⁻¹' s)) = _
  rw [Measure.addHaar_preimage_smul volume (by norm_num : (1/2 : ℝ) ≠ 0),
    measure_preimage_add_right]
  norm_num [Point]
  rw [ENNReal.inv_pow,← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 1/2)]
  norm_num

/-- The bound is a comparison of measures, valid without a density for the
external law. A shift in the allowed range keeps the image inside the core. -/
lemma shift_dom (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hk : 3 ≤ k) (hx : x ∈ outer C) :
    (uniformOn C).map (shift k x) ≤ ENNReal.ofReal ((2 : ℝ)^d) • uniformOn C := by
  have hm : Measurable (shift k x) := by unfold shift; fun_prop
  have sub : C ⊆ shift k x ⁻¹' C := fun _ hu => shift_mem hC hs hk hx hu
  have hd := Measure.map_mono (Measure.restrict_mono_set volume sub) hm
  rw [← Measure.restrict_map hm hC.1.measurableSet,shift_volume,Measure.restrict_smul] at hd
  rw [uniformOn,Measure.map_smul,smul_comm (ENNReal.ofReal ((2 : ℝ)^d)) (volume C)⁻¹]
  apply Measure.le_iff.mpr
  intro A _
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_right (Measure.le_iff'.mp hd A) _

lemma shift_bound (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hk : 3 ≤ k) (hx : x ∈ outer C) (g : Point d → ℝ)
    (hg : Continuous g) (hp : ∀ y ∈ C, 0 ≤ g y) :
    (∫ u, g (shift k x u) ∂uniformOn C) ≤ (2 : ℝ)^d * ∫ y, g y ∂uniformOn C := by
  let _ := uniform_prob hC
  have hm : Measurable (shift k x) := by unfold shift; fun_prop
  have hi := compact_integrable hC.1 (uniform_mem hC) hg
  have hn : 0 ≤ᵐ[ENNReal.ofReal ((2 : ℝ)^d) • uniformOn C] g :=
    Measure.smul_absolutelyContinuous.ae_le ((uniform_mem hC).mono fun y hy => hp y hy)
  have h := integral_mono_measure (shift_dom hC hs hk hx) hn
    (hi.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 2^d),smul_eq_mul] at h
  exact h

end OddCritical
