import JointLaw

/- Prescribed sum version adapted from JoinBlocks and EmpiricalCoupling. -/
noncomputable section
open MeasureTheory Set CentralInterval SquareFan
namespace ParaShell

theorem Joint.add {ν : Measure Plane} {n m : ℕ} {s t : Plane}
    (h : Joint n ν s) (g : Joint m ν t) : Joint (n + m) ν (s + t) := by
  obtain ⟨μ, hp, hμ, hs⟩ := h
  obtain ⟨ρ, hq, hρ, ht⟩ := g
  let A : ((Fin n → Plane) × (Fin m → Plane)) → Fin (n+m) → Plane :=
    fun z => Fin.append z.1 z.2
  have hA : Measurable A := by
    apply measurable_pi_lambda
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Function.comp_def, A, Fin.append_left] using (measurable_pi_apply j).comp
        (measurable_fst (α := Fin n → Plane) (β := Fin m → Plane))
    · simpa only [Function.comp_def, A, Fin.append_right] using (measurable_pi_apply j).comp
        (measurable_snd (α := Fin n → Plane) (β := Fin m → Plane))
  refine ⟨(μ.prod ρ).map A, Measure.isProbabilityMeasure_map hA.aemeasurable, ?_, ?_⟩
  · intro i
    rw [Measure.map_map (measurable_pi_apply i) hA]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_def, A, Fin.append_left]
      change Measure.map ((fun x => x j) ∘ Prod.fst) (μ.prod ρ) = ν
      rw [← Measure.map_map (measurable_pi_apply j) measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul, hμ]
    · simp only [Function.comp_def, A, Fin.append_right]
      change Measure.map ((fun x => x j) ∘ Prod.snd) (μ.prod ρ) = ν
      rw [← Measure.map_map (measurable_pi_apply j) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul, hρ]
  · rw [ae_map_iff hA.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_snd.ae ht] with z hz hz'
    simp only [A, Fin.sum_univ_add, Fin.append_left, Fin.append_right, hz, hz']

theorem joint_all (ν : Measure Plane) [IsProbabilityMeasure ν]
    (h : ∀ F : Plane → ℝ, Continuous F → Minor F → 0 ≤ ∫ x, F x ∂ν)
    (n : ℕ) (hn : 3 ≤ n) : Joint n ν 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hl : n < 6
    · exact joint_window ν h hn hl
    · have ha : Joint 3 ν 0 := joint_window ν h le_rfl (by decide)
      have hb := ih (n-3) (by omega) (by omega)
      simpa only [Nat.add_sub_of_le hn,zero_add] using ha.add hb

end ParaShell
