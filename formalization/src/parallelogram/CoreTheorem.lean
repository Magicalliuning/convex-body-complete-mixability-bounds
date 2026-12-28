import ShellBody
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open MeasureTheory Set CentralInterval SquareFan
namespace ParaShell

/-- Exactly the nondegenerate closed parallelograms, including their interiors. -/
def Parallelogram (H : Set Plane) : Prop := ∃ e : Plane ≃ᵃ[ℝ] Plane, H = e '' Q

lemma Parallelogram.frame {H : Set Plane} (h : Parallelogram H) : ∃ e : Frame, H = e '' Q := by
  obtain ⟨e,rfl⟩ := h
  exact ⟨AffineEquiv.toContinuousAffineEquiv e,rfl⟩

lemma body_area {K : Set Plane} (hc : IsCompact K) (hi : (interior K).Nonempty) :
    0 < areaOf K := by
  have := unit_haar
  apply ENNReal.toReal_pos_iff.mpr
  exact ⟨(isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset),
    hc.measure_lt_top⟩

/-- Uniform area on a planar convex body with a common-centroid
parallelogram occupying at least 48/49 of its area. -/
theorem parallelogramCore (K : Set Plane) (hc : IsCompact K) (hv : Convex ℝ K)
    (hi : (interior K).Nonempty)
    (h : ∃ H : Set Plane, Parallelogram H ∧ H ⊆ K ∧
      center (uniformOn H) = center (uniformOn K) ∧ 49*areaOf H ≥ 48*areaOf K) :
    ∀ n : ℕ, 3 ≤ n → CompletelyMixable n (uniformOn K) := by
  obtain ⟨H,hH,hsub,hz,hr⟩ := h
  obtain ⟨e,rfl⟩ := hH.frame
  have hQ := image_mono (f := e.symm) hsub
  have ha := frame_ratio e.symm hr
  rw [frame_back] at hQ ha
  have hc' := hc.image e.symm.continuous
  have hz' : center (uniformOn (e.symm '' K)) = 0 := by
    rw [center_uniform_map e.symm hc (body_area hc hi),← hz,
      center_uniform_map e (K := Q) (compact_box 1) (by rw [area_square]; norm_num),
      ContinuousAffineEquiv.symm_apply_apply,uniform_square,square_center]
  intro n hn
  have hm := normalized_body hc' (frame_convex e.symm hv) hQ ha hz' n hn
  have hp := area_pos_of_square hc' hQ
  have := uniform_prob_of_pos hp
  have hh := mix_frame e (uniform_int hc' hp) hm
  rwa [uniform_map,frame_forth] at hh

end ParaShell
