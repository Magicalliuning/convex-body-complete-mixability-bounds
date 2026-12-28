import AreaLimit
import FinanceDirections
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/- Product coordinates (point, level). A hollow cylinder is filled by three
   charts, the first of which lies above the graph of the norm. -/
noncomputable section
open Set MeasureTheory Filter Topology Pointwise
namespace GaugePlane.Rim

variable {p : V → ℝ}

def box (p : V → ℝ) (r : ℝ) : Set State := {x | p x ≤ r} ×ˢ Ioc 0 r

def layer (p : V → ℝ) : Set State := box p 1 \ box p (1/2)

def roof (p : V → ℝ) : Set State :=
  {w | w.2 ∈ Ioc (1/2:ℝ) 1 ∧ p w.1 < w.2}

theorem box_meas (hp : Shape p) (r : ℝ) : MeasurableSet (box p r) :=
  (hp.sublevel r).measurableSet.prod measurableSet_Ioc

theorem box_fin (hp : Shape p) (r : ℝ) : volume (box p r) ≠ ⊤ :=
  ne_of_lt ((measure_mono (prod_mono_right Ioc_subset_Icc_self)).trans_lt
    ((hp.sublevel r).prod (isCompact_Icc (a := 0) (b := r))).measure_lt_top)

theorem half_sub (p : V → ℝ) : box p (1/2) ⊆ box p 1 :=
  fun _ h => ⟨le_trans h.1 (by norm_num : (1:ℝ)/2 ≤ 1),
    h.2.1,le_trans h.2.2 (by norm_num : (1:ℝ)/2 ≤ 1)⟩

theorem roof_meas (hp : Shape p) : MeasurableSet (roof p) :=
  (measurableSet_Ioc.preimage measurable_snd).inter
    (measurableSet_lt (hp.cont.comp continuous_fst).measurable measurable_snd)

theorem roof_sub (p : V → ℝ) : roof p ⊆ layer p := by
  intro w hw
  exact ⟨⟨hw.2.le.trans hw.1.2,lt_trans (by norm_num) hw.1.1,hw.1.2⟩,
    fun hh => not_lt.mpr hh.2.2 hw.1.1⟩

theorem layer_fin (hp : Shape p) : volume (layer p) ≠ ⊤ :=
  ne_of_lt ((measure_mono sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr (box_fin hp 1)))

theorem roof_fin (hp : Shape p) : volume (roof p) ≠ ⊤ :=
  ne_of_lt ((measure_mono (roof_sub p)).trans_lt (lt_top_iff_ne_top.mpr (layer_fin hp)))

theorem unit_eq (hs : ∀ x, p (-x) = p x) : {x | p x ≤ 1} = body p := by
  ext x
  change p x ≤ 1 ↔ p x + p (-x) ≤ 2
  rw [hs]
  constructor <;> intro h <;> linarith

theorem ball_eq (hp : Shape p) {r : ℝ} (hr : 0 < r) :
    {x | p x ≤ r} = r • {x | p x ≤ 1} := by
  ext x
  constructor
  · intro hx
    refine ⟨r⁻¹ • x,?_,smul_inv_smul₀ hr.ne' _⟩
    change p (r⁻¹ • x) ≤ 1
    rw [hp.hom (by positivity),inv_mul_le_iff₀ hr,mul_one]
    exact hx
  · rintro ⟨y,hy,rfl⟩
    change p (r • y) ≤ r
    rw [hp.hom hr.le]
    exact mul_le_of_le_one_right hr.le hy

theorem open_ball_area (hp : Shape p) (hs : ∀ x, p (-x) = p x) {r : ℝ} (hr : 0 < r) :
    volume {x | p x < r} = ENNReal.ofReal (r^2) * volume (body p) := by
  have := area_haar
  have he : {x | p x < r} = r • {x | p x < 1} := by
    ext x
    constructor
    · intro hx
      refine ⟨r⁻¹ • x,?_,smul_inv_smul₀ hr.ne' _⟩
      change p (r⁻¹ • x) < 1
      rw [hp.hom (by positivity),inv_mul_lt_iff₀ hr,mul_one]
      exact hx
    · rintro ⟨y,hy,rfl⟩
      change p (r • y) < r
      rw [hp.hom hr.le]
      exact mul_lt_of_lt_one_right hr hy
  have hu : {x | p x < 1} =ᵐ[(volume : Measure V)] body p := by
    filter_upwards [hp.strict_ae] with x hx
    apply propext
    change p x < 1 ↔ x ∈ body p
    constructor
    · intro h
      rw [← unit_eq hs]
      exact h.le
    · intro h
      have hh := hx h
      rw [hs] at hh
      linarith
  rw [he,Measure.addHaar_smul,measure_congr hu]
  norm_num [V,Module.finrank_prod,abs_of_nonneg (sq_nonneg r)]

theorem roof_volume (hp : Shape p) (hs : ∀ x, p (-x) = p x) :
    volume (roof p) = ENNReal.ofReal (7/24) * volume (body p) := by
  have he : (fun r : ℝ => volume ((fun x : V => (x,r)) ⁻¹' roof p)) =
      (Ioc (1/2:ℝ) 1).indicator (fun r => ENNReal.ofReal (r^2) * volume (body p)) := by
    funext r
    by_cases hr : r ∈ Ioc (1/2:ℝ) 1
    · rw [indicator_of_mem hr]
      simpa only [roof,preimage_ofPred_eq,hr,true_and] using
        open_ball_area hp hs (lt_trans (by norm_num) hr.1)
    · rw [indicator_of_notMem hr]
      simp only [roof,preimage_ofPred_eq,hr,false_and,ofPred_false,measure_empty]
  rw [Measure.volume_eq_prod V ℝ,Measure.prod_apply_symm (roof_meas hp),he,
    lintegral_indicator measurableSet_Ioc,lintegral_mul_const _ (by fun_prop)]
  have hi : IntegrableOn (fun t : ℝ => t^2) (Ioc (1/2:ℝ) 1) volume :=
    (by fun_prop : Continuous (fun t : ℝ => t^2)).integrableOn_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => sq_nonneg x),
    ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ)/2 ≤ 1),integral_pow]
  norm_num

theorem box_volume (hp : Shape p) (hs : ∀ x, p (-x) = p x) {r : ℝ} (hr : 0 < r) :
    volume.real (box p r) = r^3 * (volume (body p)).toReal := by
  have := area_haar
  rw [measureReal_def,box,Measure.volume_eq_prod V ℝ,Measure.prod_prod,
    ball_eq hp hr,unit_eq hs,Measure.addHaar_smul,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal hr.le]
  norm_num [V,Module.finrank_prod,abs_of_nonneg (sq_nonneg r)]
  ring

theorem masses (hp : Shape p) (hs : ∀ x, p (-x) = p x) :
    volume (roof p) + volume (roof p) + volume (roof p) = volume (layer p) := by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness [roof_fin hp]) (layer_fin hp)).mp
  rw [ENNReal.toReal_add (by finiteness [roof_fin hp]) (roof_fin hp),
    ENNReal.toReal_add (roof_fin hp) (roof_fin hp),roof_volume hp hs,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)]
  change _ = volume.real (box p 1 \ box p (1/2))
  rw [measureReal_sdiff (half_sub p) (box_meas hp _) (box_fin hp _),
    box_volume hp hs (by norm_num : (0:ℝ)<1),box_volume hp hs (by norm_num : (0:ℝ)<1/2)]
  ring

theorem box_integral (hp : Shape p) (hs : ∀ x, p (-x) = p x) {r : ℝ} (hr : 0 < r)
    (f : V → ℝ) :
    (∫ w in box p r, f w.1) = r^3 * ∫ x in body p, f (r • x) := by
  have := area_haar
  rw [Measure.volume_eq_prod V ℝ,box,ball_eq hp hr,unit_eq hs,
    Measure.setIntegral_comp_smul_of_pos volume f (body p) hr]
  have he := setIntegral_prod_mul (μ := (volume : Measure V)) (ν := (volume : Measure ℝ))
    f (fun _ => 1) (r • body p) (Ioc 0 r)
  simp only [mul_one,setIntegral_const,measureReal_def,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal hr.le,smul_eq_mul] at he
  rw [he,smul_eq_mul]
  norm_num [V,Module.finrank_prod]
  field_simp

theorem layer_integral (hp : Shape p) (hs : ∀ x, p (-x) = p x)
    (f : V → ℝ) (hf : Continuous f) :
    (∫ w in layer p, f w.1) =
      (∫ x in body p, f x) - (1/8:ℝ) * ∫ x in body p, f ((1/2:ℝ) • x) := by
  have hi : IntegrableOn (fun w : State => f w.1) (box p 1) volume :=
    ((hf.comp continuous_fst).continuousOn.integrableOn_compact
      ((hp.sublevel 1).prod (isCompact_Icc (a := 0) (b := 1)))).mono_set
      (prod_mono_right Ioc_subset_Icc_self)
  rw [layer,setIntegral_sdiff (box_meas hp _) hi (half_sub p),
    box_integral hp hs (by norm_num : (0:ℝ)<1),box_integral hp hs (by norm_num : (0:ℝ)<1/2)]
  norm_num

end GaugePlane.Rim
