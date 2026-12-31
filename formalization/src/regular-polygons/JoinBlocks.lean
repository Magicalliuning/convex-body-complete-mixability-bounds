import RestSpec
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.BigOperators.Fin

/-! Same-law concatenation with the sum prescribed. Adapted from the project's
    EmpiricalCoupling.mix_add, which allowed an unspecified constant. -/
open MeasureTheory
namespace RegularMix

theorem Joint.add {P : Set E} {n m : ℕ} {s t : E}
    (h : Joint P n s) (g : Joint P m t) : Joint P (n + m) (s + t) := by
  obtain ⟨μ, hp, hμ, hs⟩ := h
  obtain ⟨ρ, hq, hρ, ht⟩ := g
  let A : ((Fin n → E) × (Fin m → E)) → Fin (n+m) → E :=
    fun z => Fin.append z.1 z.2
  have hA : Measurable A := by
    apply measurable_pi_lambda
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Function.comp_def, A, Fin.append_left] using (measurable_pi_apply j).comp
        (measurable_fst (α := Fin n → E) (β := Fin m → E))
    · simpa only [Function.comp_def, A, Fin.append_right] using (measurable_pi_apply j).comp
        (measurable_snd (α := Fin n → E) (β := Fin m → E))
  refine ⟨(μ.prod ρ).map A, Measure.isProbabilityMeasure_map hA.aemeasurable, ?_, ?_⟩
  · intro i
    rw [Measure.map_map (measurable_pi_apply i) hA]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_def, A, Fin.append_left]
      change Measure.map ((fun x => x j) ∘ Prod.fst) (μ.prod ρ) = uniformOn P
      rw [← Measure.map_map (measurable_pi_apply j) measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul, hμ]
    · simp only [Function.comp_def, A, Fin.append_right]
      change Measure.map ((fun x => x j) ∘ Prod.snd) (μ.prod ρ) = uniformOn P
      rw [← Measure.map_map (measurable_pi_apply j) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul, hρ]
  · rw [ae_map_iff hA.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_snd.ae ht] with z hz hz'
    simp only [A, Fin.sum_univ_add, Fin.append_left, Fin.append_right, hz, hz']

theorem Joint.add_zero {P : Set E} {n m : ℕ}
    (h : Joint P n 0) (g : Joint P m 0) : Joint P (n + m) 0 := by
  simpa only [zero_add] using h.add g


end RegularMix
