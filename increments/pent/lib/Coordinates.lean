import ConvexFive
import Statement

/- Adapted from the author’s earlier pentagon coordinates and measure transport.
We allow both orientations of the invertible linear part. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Normalize
variable {P : Set E} {o r s : E} {n : ℕ}
def xy (u v : ℝ) : E := WithLp.toLp 2 ![u,v]

def frame (o r s : E) (x : E) : E := o + (x 0) • r + (x 1) • s

lemma frame_xy (o r s : E) (u v : ℝ) :
    frame o r s (xy u v) = o + u • r + v • s := rfl

lemma frame_det (o r s a b c : E) :
    det (frame o r s a) (frame o r s b) (frame o r s c) =
      det 0 r s * det a b c := by
  simp only [det,frame,PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul]
  ring

lemma frame_cont (o r s : E) : Continuous (frame o r s) := by unfold frame; fun_prop

lemma frame_lin (o r s : E) : frame o r s = (fun z => z + o) ∘ lin 0 r s := by
  funext x
  change o + (x 0) • r + (x 1) • s = ((x 0) • (r-0) + (x 1) • (s-0)) + o
  rw [sub_zero,sub_zero]
  abel

def frameAffine (o r s : E) : E →ᵃ[ℝ] E where
  toFun := frame o r s
  linear := lin 0 r s
  map_vadd' p v := by
    rw [frame_lin]
    simp only [Function.comp_apply,vadd_eq_add,map_add]
    abel

lemma frame_hull5 (o r s a b c d e : E) :
    frame o r s '' hull5 a b c d e =
    hull5 (frame o r s a) (frame o r s b) (frame o r s c) (frame o r s d) (frame o r s e) := by
  have ht := (frameAffine o r s).image_convexHull {a,b,c,d,e}
  simp only [image_insert_eq,image_singleton] at ht
  exact ht

lemma frame_image_volume (o r s : E) (P : Set E) :
    volume (frame o r s '' P) = ENNReal.ofReal |det 0 r s| * volume P := by
  rw [frame_lin,image_comp,image_add_right,measure_preimage_add_right,
    Measure.addHaar_image_linearMap,det_lin]

lemma frame_law (ht : det 0 r s ≠ 0) (P : Set E) :
    (uniformOn P).map (frame o r s) = uniformOn (frame o r s '' P) := by
  have he : volume.restrict (frame o r s '' P) =
      ENNReal.ofReal |det 0 r s| • ((volume.restrict P).map (frame o r s)) := by
    ext U hU
    rw [Measure.restrict_apply hU, ← image_preimage_inter, frame_image_volume,
      Measure.smul_apply, smul_eq_mul, Measure.map_apply (frame_cont _ _ _).measurable hU,
      Measure.restrict_apply ((frame_cont _ _ _).measurable hU)]
  have hk : ENNReal.ofReal |det 0 r s| ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr ht)).ne'
  have hn : ENNReal.ofReal |det 0 r s| ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [uniformOn,uniformOn,he,frame_image_volume,Measure.map_smul,smul_smul,
    ENNReal.mul_inv (.inl hk) (.inl hn),mul_comm _ ((volume P)⁻¹),
    mul_assoc,ENNReal.inv_mul_cancel hk hn,mul_one]

theorem frame_joint (ht : det 0 r s ≠ 0) {z : E} (hj : Joint P n z) :
    Joint (frame o r s '' P) n (lin 0 r s z + n • o) := by
  obtain ⟨μ,hp,hm,hs⟩ := hj
  let F (x : Fin n → E) := fun i => frame o r s (x i)
  have hf : Measurable F :=
    measurable_pi_lambda _ fun i => (frame_cont _ _ _).measurable.comp (measurable_pi_apply i)
  refine ⟨μ.map F,Measure.isProbabilityMeasure_map hf.aemeasurable,?_,?_⟩
  · intro i
    rw [Measure.map_map (measurable_pi_apply i) hf]
    change μ.map (frame o r s ∘ (fun x => x i)) = _
    rw [← Measure.map_map (frame_cont _ _ _).measurable (measurable_pi_apply i),hm i,frame_law ht]
  · have hc : Continuous (fun x : Fin n → E => ∑ i, x i) :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    rw [ae_map_iff hf.aemeasurable (isClosed_eq hc continuous_const).measurableSet]
    filter_upwards [hs] with x hx
    simp only [F,frame_lin,Function.comp_apply,Finset.sum_add_distrib,← map_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,hx]

end PentMix.Table.Normalize
