import FanBody

/- Each projected face with positive weight has its own reflection.
   The inverse image of a point is a segment parallel to the weight
   vector, so the interiors of the lower faces do not overlap. -/
noncomputable section
open Set MeasureTheory FinanceSym3 Filter Topology
namespace PlanarReserve.Fan

variable {S K : Set E} {ι : Type} [Fintype ι] (F : Fan ι S K)

theorem face_match (i j : F.Active) {u v : ι → ℝ} (hu : u ∈ face i.val)
    (hv : v ∈ face j.val) (he : F.proj u = F.proj v) : u j = -1 := by
  let t := (-1 - v i)/F.w i
  have ht : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((cube_mem.mp hv.1) i).1) i.property.le
  have h : u = v + t • F.w := by
    apply F.proj_pin _ i
    · change u i = v i + ((-1-v i)/F.w i) * F.w i
      rw [hu.2,div_mul_cancel₀ _ i.property.ne']
      ring
    · rw [map_add,map_smul,F.proj_w,smul_zero,add_zero,he]
  refine le_antisymm ?_ ((cube_mem.mp hu.1) j).1
  rw [h]
  change v j + t * F.w j ≤ -1
  rw [hv.2]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg ht j.property.le)

theorem tile_disjoint : Pairwise (fun i j : F.Active =>
    Disjoint (interior (F.tile i)) (interior (F.tile j))) := by
  classical
  intro i j hij
  have hne : i.val ≠ j.val := fun he => hij (Subtype.ext he)
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨u,hu,eu⟩ := interior_subset hx
  obtain ⟨v,hv,ev⟩ := interior_subset hy
  have huj := F.face_match i j hu hv (eu.trans ev.symm)
  let d : ι → ℝ := Pi.single j.val 1
  have hc : Continuous (fun t : ℝ => F.proj (u - t • d)) :=
    F.proj.continuous_of_finiteDimensional.comp (by fun_prop)
  have hr : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have he := (hc.tendsto 0).eventually (show ∀ᶠ y in 𝓝 (F.proj (u - (0:ℝ) • d)),
      y ∈ F.tile i by rw [zero_smul,sub_zero,eu]; exact mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨t,ht,w,hw,ew⟩ := (hr.and (he.filter_mono nhdsWithin_le_nhds)).exists
  have hi : w i = (u - t • d) i := by
    simp only [Pi.sub_apply,Pi.smul_apply,d,Pi.single_apply,if_neg hne,smul_zero,sub_zero]
    exact (show w i = -1 from hw.2).trans (show u i = -1 from hu.2).symm
  have hwu := F.proj_pin ew i hi
  have hlow := ((cube_mem.mp hw.1) j).1
  rw [hwu] at hlow
  simp only [Pi.sub_apply,Pi.smul_apply,d,Pi.single_eq_same,smul_eq_mul,mul_one,huj] at hlow
  linarith

theorem tiles_ae : F.body =ᵐ[(volume : Measure E)] ⋃ i : F.Active, interior (F.tile i) := by
  have h : ∀ᵐ x ∂(volume : Measure E), ∀ i : F.Active, x ∉ frontier (F.tile i) := by
    apply ae_all_iff.mpr
    intro i
    rw [ae_iff]
    simp only [not_not]
    exact (F.tile_convex _).addHaar_frontier volume
  rw [F.cover]
  filter_upwards [h] with x hx
  apply propext
  constructor
  · intro h'
    obtain ⟨i,hi⟩ := mem_iUnion.mp h'
    exact mem_iUnion.mpr ⟨i,by_contra fun hn => hx i ⟨subset_closure hi,hn⟩⟩
  · intro h'
    obtain ⟨i,hi⟩ := mem_iUnion.mp h'
    exact mem_iUnion.mpr ⟨i,interior_subset hi⟩

theorem proj_single [DecidableEq ι] (i : ι) (r : ℝ) :
    F.proj (Pi.single i r) = (r/8) • F.v i := by
  change (1/8:ℝ) • ∑ j, (Pi.single i r : ι → ℝ) j • F.v j = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same,smul_smul]
    congr 1
    ring
  · intro j _ h
    rw [Pi.single_eq_of_ne h,zero_smul]

def reflect (i : ι) (y : E) := (-1/4:ℝ) • F.v i - y

theorem reflect_mem (i : ι) {y : E} (hy : y ∈ F.tile i) :
    F.reflect i y ∈ F.tile i := by
  classical
  obtain ⟨u,hu,rfl⟩ := hy
  have hui : u i = -1 := hu.2
  refine ⟨Pi.single i (-2) - u,⟨cube_mem.mpr ?_,?_⟩,?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [Pi.sub_apply,Pi.single_eq_same,hui]
      norm_num
    · have hj' := cube_mem.mp hu.1 j
      rw [Pi.sub_apply,Pi.single_eq_of_ne hj,zero_sub]
      exact ⟨neg_le_neg hj'.2,by simpa using neg_le_neg hj'.1⟩
  · change ((Pi.single i (-2) : ι → ℝ) - u) i = -1
    rw [Pi.sub_apply,Pi.single_eq_same,hui]
    norm_num
  · rw [map_sub,F.proj_single,reflect,show (-2:ℝ)/8=(-1/4) by norm_num]

theorem reflect_int (i : ι) (g : E → ℝ) :
    (∫ y in F.tile i, g (F.reflect i y)) = ∫ y in F.tile i, g y := by
  have hn : MeasurePreserving (Neg.neg : E → E) volume volume :=
    ⟨measurable_neg,Measure.map_neg_eq_self _⟩
  have hm : MeasurePreserving (F.reflect i) volume volume := by
    unfold reflect
    simp only [sub_eq_add_neg]
    exact (measurePreserving_add_left volume ((-1/4:ℝ) • F.v i)).comp hn
  have emb : MeasurableEmbedding (F.reflect i) :=
    (MeasurableEquiv.subLeft ((-1/4:ℝ) • F.v i)).measurableEmbedding
  have he : F.reflect i ⁻¹' F.tile i = F.tile i := by
    ext y
    refine ⟨fun h => ?_,F.reflect_mem i⟩
    have ht := F.reflect_mem i (show F.reflect i y ∈ F.tile i from h)
    simpa only [reflect,sub_sub_cancel] using ht
  have h := hm.setIntegral_preimage_emb emb g (F.tile i)
  rw [he] at h
  exact h

theorem average {g : E → ℝ} (hc : Continuous g)
    (h : ∀ i : F.Active, ∀ y ∈ F.tile i, 0 ≤ g y + g (F.reflect i y)) :
    0 ≤ ∫ y, g y ∂uniformOn F.body := by
  classical
  rw [uniformOn,integral_smul_measure,smul_eq_mul]
  apply mul_nonneg ENNReal.toReal_nonneg
  rw [setIntegral_congr_set F.tiles_ae,integral_iUnion_fintype
    (fun _ => isOpen_interior.measurableSet) F.tile_disjoint
    (fun i => (hc.continuousOn.integrableOn_compact (F.tile_compact i)).mono_set interior_subset)]
  refine Finset.sum_nonneg fun i _ => ?_
  have ht : interior (F.tile i) =ᵐ[(volume : Measure E)] F.tile i := by
    have hh : ∀ᵐ y ∂(volume : Measure E), y ∉ frontier (F.tile i) := by
      simpa [ae_iff] using (F.tile_convex _).addHaar_frontier volume
    filter_upwards [hh] with y hy
    apply propext
    change y ∈ interior (F.tile i) ↔ y ∈ F.tile i
    exact ⟨fun h' => interior_subset h',
      fun h' => by_contra fun hn => hy ⟨subset_closure h',hn⟩⟩
  have he := setIntegral_nonneg (μ := (volume : Measure E))
    (f := fun y => g y + g (F.reflect i y)) (F.tile_compact i).measurableSet (h i)
  have hr : Continuous (F.reflect i) := continuous_const.sub continuous_id'
  have hg : IntegrableOn (fun y => g (F.reflect i y)) (F.tile i) volume :=
    (hc.comp hr).continuousOn.integrableOn_compact (F.tile_compact i)
  rw [integral_add (hc.continuousOn.integrableOn_compact (F.tile_compact i))
    hg,F.reflect_int] at he
  rw [setIntegral_congr_set ht]
  linarith only [he]

end PlanarReserve.Fan
