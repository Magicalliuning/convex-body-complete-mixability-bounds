import ExtendRay

/- Some auxiliary points lie on the coordinate axes, so the
circulations along those lines must also be identified. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param
open Normalize
variable {R S M : ℝ} {n : ℕ} {G : E → E → ℝ}

def ThroughZero (G : E → E → ℝ) : Prop :=
  ∀ x y, det O x y = 0 → G x y = G x O + G O y

lemma anti_path (h : PathLaw G) : ThroughZero (antisym G) := by
  intro x y hd
  have he : det (turn O) (turn x) (turn y) = 0 := by rw [turn_det,hd,neg_zero]
  unfold antisym
  linarith only [h.flat hd,h.flat he,h.1 x O,h.1 y O,
    h.1 (turn x) (turn O),h.1 (turn y) (turn O)]

theorem from_flat [NeZero n] (hs : 0 < S) (hr : S < R)
    (h : ∀ G, Rules R S M n G → ThroughZero G →
      0 ≤ boundary G O (B R) (C R S) (D R S) (E₀ R)) :
    Published (shape R S) n := by
  have hp := pent hs hr
  apply (published_iff hp n).mpr
  have hJ : Joint (shape R S) n (xy M M) := by
    apply Dual.joint_of_test hp
    intro f hf
    have hg := edgeInt_law hp.1 f
    have ht := h _ ⟨anti_reverse hg,anti_turn _,(weighted hp hf).reverse hs hr⟩ (anti_path hg)
    have he := (ccw hs hr).cycle.boundary_identity hp f
    rw [anti_boundary hg] at ht
    rw [uniformOn,integral_smul_measure,smul_eq_mul]
    apply mul_nonneg ENNReal.toReal_nonneg
    change 0 ≤ 2 * boundary (edgeInt (hull5 O (B R) (C R S) (D R S) (E₀ R)) f) O (B R) (C R S)
      (D R S) (E₀ R) at ht
    rw [he] at ht
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right ht (by norm_num)) (by norm_num)
  rw [Mix,← hJ.sum_eq_centroid hp]
  exact hJ

end PentMix.Table.Param
