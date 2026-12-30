import QuadFan
import QuadPriorAll

/-! Use the earlier quadrilateral theorem to exclude redundant vertices from
the extremal pentagon reduction. Only the four-point case is imported. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Vary

variable {p : Corners} {K : Set E} {n : ℕ} {F : C(E,ℝ)}

open OMA.S_finance_convex_body_complete_mixability (IsConvexBody uniformOn_probability)

lemma exact_nonneg (hk : IsConvexBody K) (hn : 0 < n)
    (hm : Wang.Exact n K) (hf : Global n F) :
    0 ≤ ∫ x, F (x-Wang.center K) ∂PentMix.uniformOn K := by
  obtain ⟨μ,hμ,hmap,hs⟩ := hm
  let f := recenter F (Wang.center K)
  have hpos : 0 ≤ ∫ x, ∑ i, f (x i) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hs] with x hx
    change ∑ i, x i = n • Wang.center K at hx
    exact hf (fun i => x i-Wang.center K) (by rw [shift_sum,hx,sub_self])
  have hi (i : Fin n) : Integrable (fun x => f (x i)) μ := by
    have hh : Integrable f (μ.map (fun x => x i)) := by
      rw [hmap]
      exact Wang.int_on_body hk f.continuous
    exact (integrable_map_measure hh.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).mp hh
  have he (i : Fin n) : (∫ x, f (x i) ∂μ) = ∫ y, f y ∂PentMix.uniformOn K := by
    change _ = ∫ y, f y ∂OMA.S_finance_convex_body_complete_mixability.uniformOn K
    rw [← hmap i]
    exact (integral_map (μ:=μ) (φ:=fun x => x i) (f:=f)
      (measurable_pi_apply i).aemeasurable f.continuous.aestronglyMeasurable).symm
  rw [integral_finsetSum _ (f:=fun i (x : Fin n → E) => f (x i)) (fun i _ => hi i)] at hpos
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hpos
  exact nonneg_of_mul_nonneg_right hpos (Nat.cast_pos.mpr hn)

def deleted (p : Corners) := region (p 0) (p 2) (p 3) (p 4)

lemma delete_volume (h : ordered p) : area (erase p) = volume.real (deleted p) := by
  rw [area,← erased_integral h]
  simp [unitTest,deleted]

lemma delete_positive (h : ordered p) : 0 < area (erase p) := by
  have hk : IsConvexBody (deleted p) := (quad_order h).body
  rw [delete_volume h]
  exact ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (isOpen_interior.measure_pos volume hk.2.2)
    (measure_mono interior_subset))) hk.1.measure_lt_top.ne

lemma delete_value (h : ordered p) (F : C(E,ℝ)) :
    (∫ x, F x ∂PentMix.uniformOn (deleted p)) = (area (erase p))⁻¹ * score F (erase p) := by
  rw [delete_volume h,PentMix.uniformOn,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_inv,← Measure.real_def,← erased_integral h]
  rfl

lemma delete_center (h : ordered p) : center (erase p) = Wang.center (deleted p) := by
  have hi := Wang.id_int (quad_order h).body
  ext i
  change (area (erase p))⁻¹ * score (coord i) (erase p) = _
  rw [← delete_value h]
  exact (EuclideanSpace.proj i).integral_comp_comm hi

theorem quad_test (hn : 3 ≤ n) : QuadTest n := by
  intro p ho F hf
  have h := quad_order ho
  have hm : Wang.Exact n (deleted p) := (Wang.exact_iff _ h.body n).mpr
    (Wang.Quad.convex_quadrilateral_all _ _ _ _ h.independent h.crossing hn)
  have he := exact_nonneg h.body (by omega : 0 < n) hm hf
  change 0 ≤ ∫ y, recenter F (Wang.center (deleted p)) y ∂PentMix.uniformOn (deleted p) at he
  rw [delete_value ho,← delete_center ho] at he
  have hpos := nonneg_of_mul_nonneg_right he (inv_pos.mpr (delete_positive ho))
  simpa only [centered,shiftBy,score,piece_shift] using hpos

/-- All ten constraints use degenerate rows of the same reference simplex. -/
structure Obstruction (n : ℕ) (F : C(E,ℝ)) (p : Corners) : Prop where
  order : ordered p
  zero : center p = 0
  valid : Global n F
  negative : score F p < 0
  edges : AllEdges F p

theorem Critical.obstruction (h : Critical n F p) (hn : 3 ≤ n) : Obstruction n F p := by
  have ho := h.limit_failure.strict (quad_test hn)
  refine ⟨ho,?_,h.valid,h.negative,h.edges ho⟩
  ext i
  change (area p)⁻¹ * score (coord i) p = 0
  rw [centered_moment h.limit i,mul_zero]

theorem Obstruction.returns [NeZero n] (h : Obstruction n F p) :
    IsConvexBody (polygon p) ∧ ((polygon p).extremePoints ℝ).ncard = 5 ∧
      ¬ OMA.S_finance_convex_body_complete_mixability.CompletelyMixable n
        (OMA.S_finance_convex_body_complete_mixability.uniformOn (polygon p)) := by
  obtain ⟨hp,hq⟩ := valid_body h.order
  refine ⟨⟨hp.1,hp.2.1,hp.2.2.1⟩,hp.2.2.2,fun hm => ?_⟩
  have he : adjusted p = p := by
    funext i
    rw [adjusted,shiftBy,Rim.mean_eq hp hq,← center_eq hp hq,h.zero,sub_zero]
  have hn : score F (adjusted p) < 0 := by rw [he];exact h.negative
  rw [score_eq hp hq] at hn
  exact ((sign_iff hp).mpr hn).not_ge (h.valid.nonneg hp hm)

theorem strict_iff :
    ¬ AllPentagons ↔ ∃ n : ℕ, 3 ≤ n ∧ n ≤ 5 ∧ ∃ F p, Obstruction n F p := by
  constructor
  · intro h
    obtain ⟨n,hn,hu,F,p,hp⟩ := critical_iff.mp h
    exact ⟨n,hn,hu,F,p,hp.obstruction hn⟩
  rintro ⟨n,hn,_,F,p,h⟩ hall
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨hp,he,hf⟩ := h.returns
  exact hf (hall _ n hp he hn)

end PentMix.Table.Vary
