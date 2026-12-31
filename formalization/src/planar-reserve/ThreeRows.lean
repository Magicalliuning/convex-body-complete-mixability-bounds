import RimCharge

/- The affine term cancels under reflection, so only the intercept of the
   best minorant remains. No assumption on atomicity or density occurs. -/
noncomputable section
open Set MeasureTheory FinanceSym3 OddCritical Pointwise
namespace PlanarReserve

variable {C : Set E} {a : ℝ} {f : Obs} {m : ℝ} {L : Lin}

theorem density_ratio {s : ℝ} (hs : 0 < s) :
    density (5*s/4) = (16/25:ℝ) * density s := by
  unfold density
  field_simp
  ring

theorem on_tile {ι : Type} [Fintype ι]
    (F : Fan ι (a • C) (contacts f (a • C) m L))
    (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (ha : 1 ≤ a) (ha' : a < 2) (hf : BalancedTest 3 (a • C) f)
    (i : F.Active) (y : E) (hy : y ∈ F.tile i) :
    0 ≤ (m + 34*density (slack a)*(∫ u, f u ∂uniformOn C) +
        8*(avg C (5*slack a/4) f y - L y)) +
      (m + 34*density (slack a)*(∫ u, f u ∂uniformOn C) +
        8*(avg C (5*slack a/4) f (F.reflect i y) - L (F.reflect i y))) := by
  have hine := F.shift_inside hC hs ha ha'
  have h := group_charge hC hs ha ha' hf (F.v i) y (F.reflect i y) (F.inside i)
    (hine _ (F.tile_sub _ hy)) (hine _ (F.tile_sub _ (F.reflect_mem _ hy))) rfl
  have hL : m + L (F.v i) = f (F.v i) := (F.active i i.property).2
  have he : L (F.reflect i y) = (-1/4:ℝ)*L (F.v i) - L y := by
    rw [Fan.reflect,map_sub,map_smul,smul_eq_mul]
  linarith only [h,hL,he]

theorem intercept_bound (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (ha : 1 ≤ a) (ha' : a < 2) (hf : BalancedTest 3 (a • C) f)
    (hm : Best f (a • C) m L) :
    0 ≤ m + cost a * ∫ u, f u ∂uniformOn C := by
  have h₀ := interior_mono (core_sub hC hs ha) (symmetric_origin hC hs)
  have hc := hC.1.smul a
  obtain ⟨ι,inst,⟨F⟩⟩ := fan_exists h₀ inter_subset_left (contact_hull hc hm)
  let _ := uniform_prob F.body_geom
  let U := ∫ u, f u ∂uniformOn C
  let r := 5*slack a/4
  let H := avg C r f
  let b := m + 34*density (slack a)*U
  have hH : Continuous H := avg_cont hC _ _
  have hi : Integrable H (uniformOn F.body) :=
    compact_integrable F.body_geom.1 (uniform_mem F.body_geom) hH
  have hL : Integrable L (uniformOn F.body) :=
    compact_integrable F.body_geom.1 (uniform_mem F.body_geom) L.continuous
  have h := F.average (g := fun y => b + 8*(H y - L y))
    (by fun_prop) (on_tile F hC hs ha ha' hf)
  have hij : Integrable (fun y => H y - L y) (uniformOn F.body) := hi.sub hL
  have hl : (∫ y, L y ∂uniformOn F.body) = 0 := by
    rw [L.integral_comp_comm (φ := fun y => y)
      (compact_integrable F.body_geom.1 (uniform_mem F.body_geom) continuous_id'),
      uniform_center F.body_geom F.body_symm,map_zero]
  rw [integral_add (integrable_const _) (hij.const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul,integral_sub hi hL,hl,sub_zero] at h
  have hsp := slack_pos ha'
  have hb : (∫ y, H y ∂uniformOn F.body) ≤ 17*density r*U :=
    buffer hC hs (core_sub hC hs ha) hf F.body_geom F.body_symm
      (by unfold r; positivity) (F.shift_inside hC hs ha ha')
  rw [show density r = (16/25:ℝ) * density (slack a) from density_ratio hsp] at hb
  change 0 ≤ m + cost a * U
  unfold b at h
  unfold cost
  linarith only [h,hb]

theorem three_bound (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (ha : 1 ≤ a) (ha' : a < 2) (hf : BalancedTest 3 (a • C) f)
    (σ : Measure E) [IsProbabilityMeasure σ] (hσ : ∀ᵐ x ∂σ, x ∈ a • C)
    (hz : (∫ x, x ∂σ) = 0) :
    0 ≤ (∫ x, f x ∂σ) + cost a * ∫ u, f u ∂uniformOn C := by
  have h₀ := interior_mono (core_sub hC hs ha) (symmetric_origin hC hs)
  obtain ⟨m,L,hm⟩ := best_exists h₀ f
  have h := intercept_bound hC hs ha ha' hf hm
  have hc := hC.1.smul a
  have hi := compact_integrable hc hσ L.continuous
  have hl : (∫ x, L x ∂σ) = 0 := by
    rw [L.integral_comp_comm (φ := fun x => x) (compact_integrable hc hσ continuous_id'),hz,map_zero]
  have hb : (∫ x, m + L x ∂σ) ≤ ∫ x, f x ∂σ :=
    integral_mono_ae ((integrable_const _).add hi) (f.integrable _) (hσ.mono hm.1)
  rw [integral_add (integrable_const _) hi,hl,integral_const,probReal_univ,one_smul,add_zero] at hb
  exact h.trans (add_le_add_left hb _)

end PlanarReserve
