import RimLimit
import ZeroJoint

/- The simultaneous direction theorem uses Euclidean coordinates. The
   identification here preserves the ordinary two-dimensional volume. -/
noncomputable section
open MeasureTheory Set FinanceSym3 OddCritical
namespace PlanarReserve

abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev Obs := Test 2

def flat : E ≃L[ℝ] (ℝ × ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

theorem flat_pres : MeasurePreserving flat (volume : Measure E) volume := by
  have hm : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)) volume volume := by
    rw [volume_pi,Measure.volume_eq_prod]
    exact measurePreserving_finTwoArrow _
  exact hm.comp (PiLp.volume_preserving_ofLp (Fin 2))

theorem flat_law {C : Set E} (hc : IsCompact C) :
    MeasurePreserving flat.symm (GaugePlane.uniformOn (flat '' C)) (uniformOn C) := by
  have he : flat.symm ⁻¹' C = flat '' C := by
    ext v
    constructor
    · exact fun h => ⟨flat.symm v,h,flat.apply_symm_apply v⟩
    · rintro ⟨x,hx,rfl⟩
      change flat.symm (flat x) ∈ C
      rwa [ContinuousLinearEquiv.symm_apply_apply]
  have hm : MeasurePreserving flat.symm volume volume :=
    MeasurePreserving.symm flat.toHomeomorph.toMeasurableEquiv flat_pres
  have hv := hm.measure_preimage hc.measurableSet.nullMeasurableSet
  rw [GaugePlane.uniformOn,uniformOn,← he,hv]
  exact (hm.restrict_preimage hc.measurableSet).smul_measure _

theorem half_core {C : Set E} (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (f : Obs) (hf : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x+y+z=0 → 0 ≤ f x + f y + f z) :
    (∫ x, f ((1/2:ℝ) • x) ∂uniformOn C) ≤ 8 * ∫ x, f x ∂uniformOn C := by
  have hv : Convex ℝ (flat '' C) := hC.2.1.linear_image flat.toLinearEquiv.toLinearMap
  have hi : (interior (flat '' C)).Nonempty := by
    change (interior (flat.toHomeomorph '' C)).Nonempty
    rw [← Homeomorph.image_interior]
    exact hC.2.2.image _
  have hn : ∀ v, v ∈ flat '' C → -v ∈ flat '' C := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,(hs x).mp hx,map_neg _ _⟩
  have hsym (v) : v ∈ flat '' C ↔ -v ∈ flat '' C :=
    ⟨hn v,fun h => by simpa using hn _ h⟩
  let g := f.compContinuous (⟨flat.symm,flat.symm.continuous⟩ : C(ℝ × ℝ,E))
  have hg : GaugePlane.Rim.TripleTest (flat '' C) g := by
    have hsub (y) (hy : y ∈ flat '' C) : flat.symm y ∈ C := by
      obtain ⟨x,hx,rfl⟩ := hy
      rwa [ContinuousLinearEquiv.symm_apply_apply]
    intro x hx y hy z hz he
    exact hf (flat.symm x) (hsub x hx) (flat.symm y) (hsub y hy) (flat.symm z) (hsub z hz)
      (by rw [← map_add,← map_add,he,map_zero])
  have hb := GaugePlane.Rim.area_bound (hC.1.image flat.continuous) hv hi hsym g hg
  have hm := flat_law hC.1
  have emb : MeasurableEmbedding flat.symm :=
    flat.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← hm.integral_comp emb (fun x : E => f ((1/2:ℝ) • x)),
    ← hm.integral_comp emb (fun x : E => f x)]
  simp only [g,BoundedContinuousFunction.compContinuous_apply,ContinuousMap.coe_mk,
    map_smul] at hb
  exact hb

end PlanarReserve
