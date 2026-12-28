import AffineArea
import Mixture

noncomputable section
open MeasureTheory Set CentralInterval SquareFan
namespace ParaShell

variable {n : ℕ} {ν : Measure Plane}

lemma frame_sum (e : Frame) (x : Fin n → Plane) :
    (∑ i, e (x i)) = linearPart e (∑ i, x i) + n • e 0 := by
  simp only [frame_apply e (x _),Finset.sum_add_distrib,map_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin]

lemma map_joint (e : Frame) {s : Plane} (h : Joint n ν s) :
    Joint n (ν.map e) (linearPart e s + n • e 0) := by
  obtain ⟨π,hπ,hm,hz⟩ := h
  let A := fun x : Fin n → Plane => fun i => e (x i)
  have hA : Measurable A := measurable_pi_lambda _ fun i =>
    e.continuous.measurable.comp (measurable_pi_apply i)
  refine ⟨π.map A,Measure.isProbabilityMeasure_map hA.aemeasurable,?_,?_⟩
  · intro i
    rw [Measure.map_map (measurable_pi_apply i) hA, ← hm i,
      Measure.map_map e.continuous.measurable (measurable_pi_apply i)]
    rfl
  · rw [ae_map_iff hA.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
    filter_upwards [hz] with x hx
    change (∑ i, e (x i)) = _
    rw [frame_sum,hx]

lemma mix_frame (e : Frame) [IsProbabilityMeasure ν] (hi : Integrable (fun x : Plane => x) ν)
    (h : CompletelyMixable n ν) : CompletelyMixable n (ν.map e) := by
  unfold CompletelyMixable at *
  have hg := map_joint e h
  rw [center_map e hi,frame_apply e (center ν),smul_add]
  rw [map_nsmul] at hg
  exact hg

/-- Both directions use the same pointwise affine change in every slot. -/
theorem affine_iff (e : Frame) [IsProbabilityMeasure ν] (hi : Integrable (fun x : Plane => x) ν) :
    CompletelyMixable n (ν.map e) ↔ CompletelyMixable n ν := by
  refine ⟨?_,mix_frame e hi⟩
  intro h
  have hp := Measure.isProbabilityMeasure_map (μ := ν) e.continuous.measurable.aemeasurable
  have hj : Integrable (fun x : Plane => x) (ν.map e) := by
    rw [integrable_map_measure continuous_id'.aestronglyMeasurable e.continuous.measurable.aemeasurable]
    change Integrable (fun x => e x) ν
    rw [show (fun x => e x) = fun x => linearPart e x + e 0 from funext (frame_apply e)]
    exact (((linearPart e).integrable_comp_iff (φ := fun x : Plane => x)).mpr hi).add
      (integrable_const _)
  have hm := mix_frame e.symm hj h
  rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
    show e.symm ∘ e = id from funext e.symm_apply_apply,Measure.map_id] at hm
  exact hm

theorem mixture_frame (e : Frame) (ρ : ℝ) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1/56)
    (η : Measure Plane) [IsProbabilityMeasure η]
    (hs : ∀ᵐ x ∂η, x ∈ boxQ (11/10)) (hz : center η = 0)
    (n : ℕ) (hn : 3 ≤ n) : CompletelyMixable n ((mixture ρ η).map e) := by
  have hp := mixture_prob (η := η) hρ
  have hi : Integrable (fun x : Plane => x) (mixture ρ η) := by
    rw [mixture,uniform_square]
    exact ((box_int (r := 1) square_mem continuous_id').add_measure
      ((box_int hs continuous_id').smul_measure ENNReal.ofReal_ne_top)).smul_measure
        ENNReal.ofReal_ne_top
  exact mix_frame e hi (squareMixture ρ hρ hr η hs hz n hn)

end ParaShell
