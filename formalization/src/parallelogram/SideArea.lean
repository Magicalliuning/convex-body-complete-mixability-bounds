import AreaLaw

/- A bound from the actual area of slices of the part outside the core. -/
noncomputable section
open MeasureTheory Set CentralInterval SquareFan
namespace ParaShell

def sliceLen (S : Set Plane) (x : ℝ) := volume.real (Prod.mk x ⁻¹' S)

lemma slices (S : Set Plane) (hm : MeasurableSet S) (hf : volume S ≠ ⊤) :
    Integrable (sliceLen S) ∧ (∫ x, sliceLen S x) = areaOf S := by
  let f : Plane → ℝ := S.indicator 1
  have hi : Integrable f (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hm).mpr (integrableOn_const hf)
  have he (x : ℝ) : (∫ y, f (x,y)) = sliceLen S x := by
    have hx : MeasurableSet (Prod.mk x ⁻¹' S) := hm.preimage (by fun_prop)
    rw [sliceLen,← integral_indicator_one hx]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
      (Set.indicator_comp_right (Prod.mk x) (g := (1 : Plane → ℝ)) (s := S) (x := y)).symm)
  have ha := hi.integral_prod_left
  have hb := integral_prod f hi
  simp_rw [he] at ha hb
  rw [← Measure.volume_eq_prod,show f = S.indicator 1 from rfl,integral_indicator_one hm] at hb
  exact ⟨ha,hb.symm⟩

variable {K : Set Plane} {p : Plane} {s : ℝ}

lemma slice_finite (hc : IsCompact K) (s : ℝ) :
    volume (Prod.mk s ⁻¹' (K \ Q)) ≠ ⊤ := by
  apply measure_ne_top_of_subset _ (hc.image (continuous_snd (X := ℝ) (Y := ℝ))).measure_lt_top.ne
  intro y hy
  exact ⟨(s,y),hy.1,rfl⟩

lemma below_edge (hK : Convex ℝ K) (hQ : Q ⊆ K) (hp : p ∈ K)
    (ha : 1 < p.1) (hs : s ∈ Ioc 1 p.1) (t : ℝ) (ht : t = (s-1)/(p.1-1))
    (ht' : t < 1) :
    Icc (t*p.2-(1-t)) (t*p.2+(1-t)) ⊆ Prod.mk s ⁻¹' (K \ Q) := by
  intro y hy
  have h₁ : 0 < 1-t := by linarith
  have h₂ : 0 ≤ t := by rw [ht]; exact div_nonneg (sub_nonneg.mpr hs.1.le) (sub_nonneg.mpr ha.le)
  let z := (y-t*p.2)/(1-t)
  have hz : z ∈ J :=
    ⟨(le_div_iff₀ h₁).mpr (by linarith only [hy.1]),
      (div_le_iff₀ h₁).mpr (by linarith only [hy.2])⟩
  have hb : ((1:ℝ),z) ∈ Q := ⟨⟨by norm_num,le_rfl⟩,hz⟩
  have hm := hK (hQ hb) hp h₁.le h₂ (by ring)
  have he : (1-t) • ((1:ℝ),z) + t • p = (s,y) := by
    have h₃ := (eq_div_iff (by linarith : p.1-1 ≠ 0)).mp ht
    have h₄ := (eq_div_iff h₁.ne').mp (show z = (y-t*p.2)/(1-t) from rfl)
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
      linarith only [h₃,h₄]
  rw [he] at hm
  exact ⟨hm,fun he' => (not_le.mpr hs.1) he'.1.2⟩

lemma edge_slice (hc : IsCompact K) (hK : Convex ℝ K) (hQ : Q ⊆ K) (hp : p ∈ K)
    (ha : 1 < p.1) (hs : s ∈ Ioc 1 p.1) :
    2*(1-(s-1)/(p.1-1)) ≤ sliceLen (K \ Q) s := by
  let t := (s-1)/(p.1-1)
  have ht : t ≤ 1 := (div_le_iff₀ (by linarith : 0 < p.1-1)).mpr (by linarith [hs.2])
  change 2*(1-t) ≤ _
  rcases ht.eq_or_lt with he|he
  · rw [he,sub_self,mul_zero]
    exact measureReal_nonneg
  have hm := measureReal_mono (below_edge hK hQ hp ha hs t rfl he) (slice_finite hc s)
  rw [Real.volume_real_Icc_of_le (by linarith)] at hm
  unfold sliceLen
  linarith only [hm]

lemma edge_integral {a : ℝ} (ha : 1 < a) :
    (∫ x in Ioc 1 a, 2*(1-(x-1)/(a-1))) = a-1 := by
  have hi : Continuous (fun x : ℝ => (x-1)/(a-1)) := by fun_prop
  rw [← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hi.intervalIntegrable _ _),
    intervalIntegral.integral_div,intervalIntegral.integral_sub
      (continuous_id'.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_id,intervalIntegral.integral_const,smul_eq_mul]
  have h : 0 < a-1 := by linarith
  field_simp
  ring

lemma square_meas : MeasurableSet Q := (compact_box 1).measurableSet

lemma edge_area (hc : IsCompact K) (hK : Convex ℝ K) (hQ : Q ⊆ K) (hp : p ∈ K)
    (ha : 1 < p.1) : p.1-1 ≤ areaOf K - areaOf Q := by
  have hm := hc.measurableSet.diff square_meas
  obtain ⟨hi,he⟩ := slices (K \ Q) hm (measure_ne_top_of_subset sdiff_subset hc.measure_lt_top.ne)
  have hh : Continuous (fun s : ℝ => 2*(1-(s-1)/(p.1-1))) := by fun_prop
  have hl := setIntegral_mono_on (hh.intervalIntegrable (μ := volume) 1 p.1).1 hi.integrableOn
    measurableSet_Ioc (fun _ hs => edge_slice hc hK hQ hp ha hs)
  have hu := setIntegral_le_integral (s := Ioc 1 p.1) hi
    (Filter.Eventually.of_forall (fun _ => measureReal_nonneg))
  rw [edge_integral ha] at hl
  rw [he,areaOf,measureReal_sdiff hQ square_meas hc.measure_lt_top.ne] at hu
  exact hl.trans hu

lemma right_bound (hc : IsCompact K) (hK : Convex ℝ K) (hQ : Q ⊆ K)
    (hr : 48 * areaOf K ≤ 49 * areaOf Q) (hp : p ∈ K) : p.1 ≤ 11/10 := by
  rcases le_or_gt p.1 1 with ha|ha
  · linarith
  linarith only [edge_area hc hK hQ hp ha,hr,area_square]

end ParaShell
