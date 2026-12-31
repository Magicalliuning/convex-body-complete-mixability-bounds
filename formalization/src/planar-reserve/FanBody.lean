import ContactFan

/- Project the cube with generators vᵢ/8. The faces encountered when
   moving in the negative weight direction cover its image. -/
noncomputable section
open Set MeasureTheory FinanceSym3 Filter Topology Pointwise
namespace PlanarReserve.Fan

variable {S K : Set E} {ι : Type} [Fintype ι] (F : Fan ι S K)

def proj : (ι → ℝ) →ₗ[ℝ] E where
  toFun u := (1/8:ℝ) • ∑ i, u i • F.v i
  map_add' u v := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib,smul_add]
  map_smul' a u := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum,RingHom.id_apply]
    exact smul_comm _ _ _

def cube (ι : Type) := Icc (-1 : ι → ℝ) 1

def face (i : ι) := cube ι ∩ {u | u i = -1}

def body := F.proj '' cube ι

def tile (i : ι) := F.proj '' face i

abbrev Active := {i : ι // 0 < F.w i}

omit [Fintype ι] in
theorem cube_mem {u : ι → ℝ} : u ∈ cube ι ↔ ∀ i, u i ∈ Icc (-1:ℝ) 1 := by
  exact ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

theorem proj_full : Function.Surjective F.proj := by
  intro z
  obtain ⟨u,hu⟩ := F.full ((8:ℝ) • z)
  refine ⟨u,?_⟩
  change (1/8:ℝ) • (∑ i, u i • F.v i) = z
  rw [hu,smul_smul,show (1/8:ℝ)*8=1 by norm_num,one_smul]

theorem proj_w : F.proj F.w = 0 := by
  change (1/8:ℝ) • (∑ i, F.w i • F.v i) = 0
  rw [F.zero,smul_zero]

theorem proj_pin {u v : ι → ℝ} (h : F.proj u = F.proj v)
    (i : F.Active) (hi : u i = v i) : u = v := by
  have he : F.proj (u-v) = 0 := by rw [map_sub,h,sub_self]
  change (1/8:ℝ) • (∑ j, (u-v) j • F.v j) = 0 at he
  exact sub_eq_zero.mp (F.pin _ ((smul_eq_zero.mp he).resolve_left (by norm_num))
    i i.property (sub_eq_zero.mpr hi))

theorem cube_nhds : cube ι ∈ 𝓝 (0:ι → ℝ) := by
  apply mem_of_superset (Metric.closedBall_mem_nhds _ zero_lt_one)
  intro u hu
  rw [Metric.mem_closedBall,dist_zero_right] at hu
  rw [cube_mem]
  exact fun i => abs_le.mp ((norm_le_pi_norm u i).trans hu)

theorem body_geom : IsConvexBody F.body := by
  have hc : IsCompact (cube ι) := isCompact_Icc
  have hn := (F.proj.isOpenMap_of_finiteDimensional F.proj_full).image_mem_nhds cube_nhds
  rw [map_zero] at hn
  exact ⟨hc.image F.proj.continuous_of_finiteDimensional,
    (convex_Icc _ _).linear_image F.proj,0,mem_interior_iff_mem_nhds.mpr hn⟩

theorem body_symm (x : E) : x ∈ F.body ↔ -x ∈ F.body := by
  have h (y : E) (hy : y ∈ F.body) : -y ∈ F.body := by
    obtain ⟨u,hu,rfl⟩ := hy
    exact ⟨-u,⟨neg_le_neg hu.2,by simpa only [neg_neg] using neg_le_neg hu.1⟩,map_neg _ _⟩
  exact ⟨h x,fun hx => by simpa using h _ hx⟩

theorem tile_compact (i : ι) : IsCompact (F.tile i) :=
  (isCompact_Icc.inter_right (isClosed_eq (continuous_apply i) continuous_const)).image
    F.proj.continuous_of_finiteDimensional

theorem tile_convex (i : ι) : Convex ℝ (F.tile i) :=
  ((convex_Icc _ _).inter (convex_hyperplane (LinearMap.proj i :
    (ι → ℝ) →ₗ[ℝ] ℝ).isLinear _)).linear_image F.proj

theorem tile_sub (i : ι) : F.tile i ⊆ F.body := Set.image_mono inter_subset_left

theorem has_active : Nonempty F.Active := by
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (F.total.trans_ne one_ne_zero)
  exact ⟨i,lt_of_le_of_ne (F.pos i) hi.symm⟩

theorem cover : F.body = ⋃ i : F.Active, F.tile i := by
  classical
  apply Subset.antisymm _ (iUnion_subset fun i => F.tile_sub _)
  rintro _ ⟨u,hu,rfl⟩
  let _ := F.has_active
  let t (i : F.Active) := (u i + 1)/F.w i
  obtain ⟨i,_,hmin⟩ := Finset.univ.exists_min_image t Finset.univ_nonempty
  have ht : 0 ≤ t i := div_nonneg (by linarith only [(cube_mem.mp hu i).1]) i.property.le
  have he : (u - t i • F.w) i = -1 := by
    change u i - ((u i + 1) / F.w i) * F.w i = -1
    rw [div_mul_cancel₀ _ i.property.ne']
    ring
  refine mem_iUnion.mpr ⟨i,u - t i • F.w,⟨?_,he⟩,?_⟩
  · apply cube_mem.mpr
    intro j
    have hj := cube_mem.mp hu j
    change u j - t i * F.w j ∈ Icc (-1:ℝ) 1
    refine ⟨?_,(sub_le_self _ (mul_nonneg ht (F.pos j))).trans hj.2⟩
    rcases (F.pos j).eq_or_lt with h|h
    · rw [← h,mul_zero,sub_zero]
      exact hj.1
    have hm : t i ≤ (u j+1)/F.w j := hmin ⟨j,h⟩ (Finset.mem_univ _)
    linarith only [(le_div_iff₀ h).mp hm]
  · rw [map_sub,map_smul,F.proj_w,smul_zero,sub_zero]

end PlanarReserve.Fan
