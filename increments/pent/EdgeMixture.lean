import MarginFloor

/-! A relaxation of the joint-law problem. The sum of the marginals may
include linearly weighted side measures. The coefficient of area may vanish.
Only a family-wide implication will be used. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Vary

variable {p : Corners} {n : ℕ} {F : C(E,ℝ)} {d : ℝ}

/-- The two triangular parameters give opposite linear densities along a side. -/
def edgeSum (F : C(E,ℝ)) (p : Corners) (b c : Fin 5 → ℝ) :=
  ∑ i, (b i * tri F (p i) (p i) (p (Rim.turn i)) +
      c i * tri F (p i) (p (Rim.turn i)) (p (Rim.turn i)))

lemma AllEdges.at_turn (h : AllEdges F p) (i : Fin 5) : EdgeZero F (p i) (p (Rim.turn i)) := by
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

lemma AllEdges.zero_sum (h : AllEdges F p) (b c : Fin 5 → ℝ) : edgeSum F p b c = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [(h.at_turn i).1,(h.at_turn i).2,mul_zero,mul_zero,zero_add]

/-- Only the sum of the marginals is specified. -/
def Aggregate (n : ℕ) (p : Corners) (Q : C(E,ℝ) → ℝ) : Prop :=
  ∃ μ : Measure (Fin n → E), IsProbabilityMeasure μ ∧
    (∀ᵐ x ∂μ, ∀ i, x i ∈ polygon p) ∧ (∀ᵐ x ∂μ, ∑ i, x i = 0) ∧
    ∀ H : C(E,ℝ), Integrable (fun x => ∑ i, H (x i)) μ ∧
      (∫ x, ∑ i, H (x i) ∂μ) = Q H

theorem aggregate_uniform (ho : ordered p) (hz : center p = 0) (hm : Mix (polygon p) n) :
    Aggregate n p (fun H => (n:ℝ)*(volume.real (polygon p))⁻¹ * score H p) := by
  obtain ⟨hp,hc⟩ := valid_body ho
  obtain ⟨μ,hμ,hmap,hs⟩ := hm
  have hmem : ∀ᵐ x ∂μ, ∀ i, x i ∈ polygon p := by
    refine ae_all_iff.mpr fun i => ae_of_ae_map (measurable_pi_apply i).aemeasurable ?_
    rw [hmap]
    exact Pair.uniform_ae hp
  rw [← center_eq hp hc,hz,smul_zero] at hs
  refine ⟨μ,hμ,hmem,hs,?_⟩
  intro H
  have hi (i : Fin n) : Integrable (fun x => H (x i)) μ := by
    have hh : Integrable H (μ.map (fun x => x i)) := by
      rw [hmap]
      exact integrable_unif hp H.continuous
    exact (integrable_map_measure hh.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp hh
  have he (i : Fin n) : (∫ x, H (x i) ∂μ) = (volume.real (polygon p))⁻¹ * score H p := by
    have he' : (∫ x, H (x i) ∂μ) = ∫ y, H y ∂uniformOn (polygon p) := by
      rw [← hmap i]
      exact (integral_map (μ:=μ) (φ:=fun x => x i) (f:=H)
        (measurable_pi_apply i).aemeasurable H.continuous.aestronglyMeasurable).symm
    rw [he',uniformOn,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
      ← Measure.real_def,hc.integral_fan hp H]
    rfl
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (f:=fun i (x : Fin n → E) => H (x i)) (fun i _ => hi i)]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

theorem Aggregate.positive {Q : C(E,ℝ) → ℝ} (hm : Aggregate n p Q) (hn : 0 < n)
    (hf : Margin n F d) (hd : 0 < d) : 0 < Q F := by
  obtain ⟨μ,hμ,_,hz,h⟩ := hm
  obtain ⟨hi,hi'⟩ := h F
  have hv := integral_mono_ae (integrable_const ((n:ℝ)*d)) hi (hz.mono (fun x hx => hf x hx))
  rw [integral_const,probReal_univ,one_smul,hi'] at hv
  exact lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hn) hd) hv

def EdgeMixture (n : ℕ) (p : Corners) : Prop :=
  ∃ (a : ℝ) (b c : Fin 5 → ℝ), 0 ≤ a ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ c i) ∧
    Aggregate n p (fun H => a * score H p + edgeSum H p b c)

theorem EdgeMixture.of_mix (ho : ordered p) (hz : center p = 0) (hm : Mix (polygon p) n) :
    EdgeMixture n p := by
  refine ⟨(n:ℝ)*(volume.real (polygon p))⁻¹,0,0,
    mul_nonneg (Nat.cast_nonneg n) (inv_nonneg.mpr measureReal_nonneg),
    fun _ => le_rfl,fun _ => le_rfl,?_⟩
  simpa only [edgeSum,Pi.zero_apply,zero_mul,add_zero,Finset.sum_const_zero]
    using aggregate_uniform ho hz hm

theorem EdgeMixture.excludes (hm : EdgeMixture n p) (hn : 0 < n)
    (hf : Margin n F d) (hd : 0 < d) (he : AllEdges F p) (hs : score F p ≤ 0) : False := by
  obtain ⟨a,b,c,ha,_,_,h⟩ := hm
  have hv : 0 < a * score F p + edgeSum F p b c := h.positive hn hf hd
  rw [he.zero_sum b c,add_zero] at hv
  exact hv.not_ge (mul_nonpos_of_nonneg_of_nonpos ha hs)

end PentMix.Table.Vary
