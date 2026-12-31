import BetaMoments

/- Conditional test identity and the sum of squared barycentric coordinates. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

variable {d : ℕ}

lemma dirac_one : Law (Measure.dirac (1 : Vec 1)) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · apply (ae_dirac_iff (isCompact_stdSimplex ℝ (Fin 1)).measurableSet).mpr
    exact ⟨fun _ => zero_le_one, by simp⟩
  · intro a _ hs
    have ha : a ≤ (1 : Vec 1) := by
      intro i
      rw [Fin.sum_univ_one] at hs
      rw [Subsingleton.elim i (0 : Fin 1)]
      exact hs
    rw [Measure.real, Measure.dirac_apply_of_mem (show (1 : Vec 1) ∈ Ici a from ha)]
    simp

lemma exists_law (hd : 0 < d) : ∃ μ : Measure (Vec d), Law μ := by
  induction d with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n; exact ⟨_,dirac_one⟩
    have hp : 0 < n := by omega
    obtain ⟨μ,hμ⟩ := ih hp
    exact ⟨_,insert_law hμ hp 0⟩

lemma slice_integral (hd : 0 < d) {μ : Measure (Vec (d+1))} (hμ : Law μ)
    {ν : Measure (Vec d)} (hν : Law ν) (j : Fin (d+1))
    {f : Vec (d+1) → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂μ) = ∫ s, ∫ z, f (insert j s z) ∂ν ∂beta d := by
  have := hν.prob
  have := beta_prob hd
  have hi := simplex_integrable (insert_law hν hd j) hf
  rw [hμ.ext (insert_law hν hd j),
    integral_map (insert_cont j).measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ (hi.comp_measurable (insert_cont j).measurable)

lemma coord_integral (hd : 0 < d) {μ : Measure (Vec (d+1))} (hμ : Law μ)
    (j : Fin (d+1)) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x, f (x j) ∂μ) = ∫ s, f s ∂beta d := by
  obtain ⟨ν,hν⟩ := exists_law hd
  have := hν.prob
  rw [slice_integral hd hμ hν j (f := fun x => f (x j)) (hf.comp (continuous_apply j))]
  simp only [insert_same, integral_const, probReal_univ, one_smul]

def energy (x : Vec d) : ℝ := ∑ j, (x j)^2

lemma energy_cont (d : ℕ) : Continuous (energy (d := d)) := by unfold energy; fun_prop

lemma energy_le {x : Vec d} (hx : x ∈ Δ d) : energy x ≤ 1 := by
  rw [← hx.2]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨ha,hb⟩ := mem_unit hx i
  nlinarith

lemma energy_mean (hd : 0 < d) {μ : Measure (Vec d)} (hμ : Law μ) :
    (∫ x, energy x ∂μ) = 2 / ((d:ℝ)+1) := by
  have := hμ.prob
  cases d with
  | zero => omega
  | succ n =>
    by_cases hn : n = 0
    · subst n
      rw [hμ.ext dirac_one, integral_dirac]
      norm_num [energy]
    have hp : 0 < n := by omega
    have e (j : Fin (n+1)) :
        (∫ x, (x j)^2 ∂μ) = 2 / (((n:ℝ)+1)*(n+2)) :=
      (coord_integral hp hμ j (f := fun s => s^2) (by fun_prop)).trans (beta_square hp)
    unfold energy
    rw [integral_finsetSum _ (fun i _ => simplex_integrable hμ (by fun_prop))]
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
    field_simp
    ring

lemma insert_energy (j : Fin (d+1)) (s : ℝ) (z : Vec d) :
    energy (insert j s z) = s^2 + (1-s)^2 * energy z := by
  unfold energy
  rw [Fin.sum_univ_succAbove _ j, insert_same]
  simp only [insert_rest, mul_pow, Finset.mul_sum]

end SimplexCone
