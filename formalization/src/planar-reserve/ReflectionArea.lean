import MeasurableSandwich

/- A cap estimate without choosing a separating functional. If 15x/16
   misses the core, the two translates obtained from y and -y cannot
   both lie in the core, since their midpoint would then lie there. -/
noncomputable section
open Set MeasureTheory FinanceSym3 OddCritical Pointwise
namespace PlanarReserve

variable {C K : Set E}

theorem convex_interior_of_area (hv : Convex ℝ C) (ha : 0 < volume.real C) :
    (interior C).Nonempty := by
  by_contra h
  have he : interior C = ∅ := not_nonempty_iff_eq_empty.mp h
  have hh : C ⊆ frontier C := by
    rw [frontier,he,sdiff_empty]
    exact subset_closure
  have hz := measure_mono_null hh (hv.addHaar_frontier volume)
  rw [measureReal_def,hz,ENNReal.toReal_zero] at ha
  exact ha.false

theorem paired_cap (hC : IsConvexBody C) (hs : ∀ y, y ∈ C ↔ -y ∈ C)
    (hK : IsConvexBody K) (hsub : C ⊆ K) {x : E} (hx : x ∈ K)
    (hmiss : (15/16:ℝ) • x ∉ C) :
    volume.real C ≤ 512 * volume.real (K \ C) := by
  let z := (15/16:ℝ) • x
  let D := K \ C
  let A := (1/16:ℝ) • C
  let B := (fun v => v+z) ⁻¹' D
  have hm : MeasurableSet B :=
    (hK.1.measurableSet.diff hC.1.measurableSet).preimage (by fun_prop)
  have hb : volume B = volume D := measure_preimage_add_right volume z D
  have hneg : volume (-B) = volume B := by
    have hn : MeasurePreserving (Neg.neg : E → E) volume volume :=
      ⟨measurable_neg,Measure.map_neg_eq_self _⟩
    exact hn.measure_preimage hm.nullMeasurableSet
  have ht : volume B ≠ ⊤ := by
    rw [hb]
    exact ne_of_lt ((measure_mono sdiff_subset).trans_lt hK.1.measure_lt_top)
  have hnt : volume (-B) ≠ ⊤ := by rwa [hneg]
  have ht' : volume (B ∪ -B) ≠ ⊤ :=
    ne_of_lt ((measure_union_le B (-B)).trans_lt (ENNReal.add_lt_top.mpr
      ⟨lt_top_iff_ne_top.mpr ht,lt_top_iff_ne_top.mpr hnt⟩))
  have hin (u : E) (hu : u ∈ A) : u+z ∈ K := by
    obtain ⟨y,hy,rfl⟩ := hu
    exact hK.2.1 (hsub hy) hx (by norm_num : (0:ℝ) ≤ 1/16)
      (by norm_num : (0:ℝ) ≤ 15/16) (by norm_num)
  have hu : A ⊆ B ∪ -B := by
    intro u hw
    have hw' : -u ∈ A := (scaled_symm hs (1/16) _).mp hw
    by_contra ho
    have h₁ : u+z ∈ C := by
      by_contra h
      exact ho (Or.inl (show u ∈ B from ⟨hin u hw,h⟩))
    have h₂ : -u+z ∈ C := by
      by_contra h
      exact ho (Or.inr (show u ∈ -B from ⟨hin (-u) hw',h⟩))
    have h := hC.2.1 h₁ h₂ (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    rw [show (1/2:ℝ) • (u+z)+(1/2:ℝ) • (-u+z) = z by module] at h
    exact hmiss h
  have h := (measureReal_mono (μ := volume) hu ht').trans (measureReal_union_le B (-B))
  have h₁ : volume.real (-B) = volume.real B := congrArg ENNReal.toReal hneg
  have h₂ : volume.real B = volume.real (K \ C) := congrArg ENNReal.toReal hb
  rw [h₁,h₂] at h
  unfold A at h
  rw [scaled_area] at h
  linarith only [h]

theorem reflection_bound (hC : IsConvexBody C) (hs : ∀ y, y ∈ C ↔ -y ∈ C)
    (hK : IsConvexBody K) (hsub : C ⊆ K)
    (harea : (556/557:ℝ) * volume.real K ≤ volume.real C) :
    K ⊆ (16/15:ℝ) • C := by
  intro x hx
  rw [mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (16/15:ℝ) ≠ 0),
    show (16/15:ℝ)⁻¹ = 15/16 by norm_num]
  by_contra h
  have hh := paired_cap hC hs hK hsub hx h
  rw [measureReal_sdiff hsub hC.1.measurableSet hK.1.measure_ne_top] at hh
  have hk : 0 < volume.real K := ENNReal.toReal_pos (volume_ne_zero hK) hK.1.measure_ne_top
  linarith only [hh,harea,hk]

theorem reflectionArea (K : Set E) (hK : IsConvexBody K)
    (hz : (∫ x, x ∂uniformOn K) = 0)
    (harea : (556/557:ℝ) * volume.real K ≤ volume.real (K ∩ -K))
    (n : ℕ) (hn : 3 ≤ n) :
    ∃ π : Measure (Fin n → E), IsProbabilityMeasure π ∧
      (∀ i, π.map (fun v => v i) = uniformOn K) ∧ ∀ᵐ v ∂π, ∑ i, v i = 0 := by
  let C := K ∩ -K
  have hpos : 0 < volume.real K := ENNReal.toReal_pos (volume_ne_zero hK) hK.1.measure_ne_top
  have hp : 0 < volume.real C := lt_of_lt_of_le (by positivity) harea
  have hv : Convex ℝ C := hK.2.1.inter hK.2.1.neg
  have hC : IsConvexBody C := ⟨hK.1.inter hK.1.neg,hv,convex_interior_of_area hv hp⟩
  have hs : ∀ x, x ∈ C ↔ -x ∈ C := by
    intro x
    simp only [C,mem_inter_iff,mem_neg,neg_neg,and_comm]
  have hsub : C ⊆ K := inter_subset_left
  have hout := reflection_bound hC hs hK hsub harea
  exact volume_joint hC hs (by norm_num : (1:ℝ) ≤ 16/15) (by norm_num)
    (by norm_num : (0:ℝ) < 1/556) (by norm_num) hK.1.measurableSet.nullMeasurableSet
    hK.1.isBounded hz hsub hout (by unfold C; linarith only [harea]) n hn

end PlanarReserve
