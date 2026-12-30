import CentroidChord
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Topology.Order.IntermediateValue

/-! A pair of points on the boundary with a prescribed midpoint.
The gauge normalization follows the argument in the author's GaugePerimeter. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace PentMix.Table.Rim
open Normalize

variable {P : Set E} {q : E}

private def arc (t : ℝ) : E := xy (1-2*t) (t*(1-t))

private lemma on_arc (t : ℝ) : arc t ≠ 0 := by
  intro h
  have hx : 1-2*t=0 := congrArg (fun p : E => p 0) h
  have hy : t*(1-t)=0 := congrArg (fun p : E => p 1) h
  rcases mul_eq_zero.mp hy with ht|ht <;> linarith

lemma opposite (hc : IsCompact P) (hv : Convex ℝ P) (h₀ : P ∈ 𝓝 (0:E)) :
    ∃ x ∈ frontier P, -x ∈ frontier P := by
  have ha : Continuous arc := by
    unfold arc xy
    fun_prop
  have he : arc 1 = -arc 0 := by
    ext l
    fin_cases l <;> norm_num [arc,xy]
  have hf : Continuous (fun t => gauge P (arc t)) := (continuous_gauge hv h₀).comp ha
  have hg : Continuous (fun t => gauge P (-arc t)) := (continuous_gauge hv h₀).comp ha.neg
  have hI : IsPreconnected (Icc (0:ℝ) 1) := isPreconnected_Icc
  have hlo := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hhi := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hit : ∃ t ∈ Icc (0:ℝ) 1, gauge P (arc t) = gauge P (-arc t) := by
    rcases le_total (gauge P (arc 0)) (gauge P (-arc 0)) with h | h
    · exact hI.intermediate_value₂ hlo hhi hf.continuousOn hg.continuousOn h
        (by simpa only [he,neg_neg] using h)
    · exact hI.intermediate_value₂ hhi hlo hf.continuousOn hg.continuousOn
        (by simpa only [he,neg_neg] using h) h
  obtain ⟨t,_,ht⟩ := hit
  have hp := (gauge_pos (absorbent_nhds_zero h₀) (hc.isVonNBounded ℝ)).mpr (on_arc t)
  refine ⟨(gauge P (arc t))⁻¹ • arc t,?_,?_⟩
  · rw [← gauge_eq_one_iff_mem_frontier hv h₀,gauge_smul_of_nonneg (inv_pos.mpr hp).le,
      smul_eq_mul,inv_mul_cancel₀ hp.ne']
  · rw [← smul_neg,← gauge_eq_one_iff_mem_frontier hv h₀,
      gauge_smul_of_nonneg (inv_pos.mpr hp).le,smul_eq_mul,← ht,inv_mul_cancel₀ hp.ne']

theorem boundary_pair (hc : IsCompact P) (hv : Convex ℝ P) (hq : q ∈ P) :
    ∃ x ∈ frontier P, ∃ y ∈ frontier P, x+y=q+q := by
  by_cases hi : q ∈ interior P
  · let U := (fun x : E => q+x) ⁻¹' P
    have he : U = (fun x => -q+x) '' P := by
      ext x
      constructor
      · intro hx
        exact ⟨q+x,hx,by abel⟩
      · rintro ⟨x,hx,rfl⟩
        change q+(-q+x) ∈ P
        rwa [show q+(-q+x)=x by abel]
    have hk : IsCompact U := by
      rw [he]
      exact hc.image (continuous_const.add continuous_id)
    have hu : Convex ℝ U := by rw [he];exact hv.translate (-q)
    have h₀ : U ∈ 𝓝 (0:E) := by
      have ht : Tendsto (fun x : E => q+x) (𝓝 0) (𝓝 q) := by
        have hc' : ContinuousAt (fun x : E => q+x) 0 := by fun_prop
        have hm : Tendsto (fun x : E => q+x) (𝓝 0) (𝓝 (q+0)) := hc'
        rwa [add_zero] at hm
      exact ht (mem_interior_iff_mem_nhds.mp hi)
    obtain ⟨z,hz,hw⟩ := opposite hk hu h₀
    have hmem {x : E} (hx : x ∈ frontier U) : q+x ∈ frontier P := by
      have hm : x ∈ U := by rw [← hk.isClosed.closure_eq];exact hx.1
      refine ⟨subset_closure hm,fun hh => hx.2 ?_⟩
      apply mem_interior_iff_mem_nhds.mpr
      exact (continuous_const.add continuous_id : Continuous (fun x : E => q+x)).continuousAt
        (x:=x) (mem_interior_iff_mem_nhds.mp hh)
    exact ⟨q+z,hmem hz,q+ -z,hmem hw,by abel⟩
  · have hb : q ∈ frontier P := ⟨subset_closure hq,hi⟩
    exact ⟨q,hb,q,hb,rfl⟩

end PentMix.Table.Rim
