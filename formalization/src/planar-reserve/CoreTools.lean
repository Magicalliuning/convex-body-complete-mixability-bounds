import RimEuclidean

/- The uniform integration identities and universal row test come from
   item 22. Concatenation is item 21 (EmpiricalCoupling) with a free dimension. -/
noncomputable section
open Set MeasureTheory FinanceSym3 Pointwise
namespace OddCritical
variable {d : ℕ} {C : Set (Point d)} {m n : ℕ} {ν : Measure (Point d)}
lemma uniform_mem (hC : IsConvexBody C) : ∀ᵐ x ∂uniformOn C, x ∈ C := by
  apply Measure.smul_absolutelyContinuous.ae_le
  exact ae_restrict_mem hC.1.measurableSet

lemma uniform_neg (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C) :
    (uniformOn C).map Neg.neg = uniformOn C := by
  have ht : Neg.neg ⁻¹' C = C := Set.ext fun y => (hs y).symm
  have he := Measure.restrict_map (μ := (volume : Measure (Point d)))
    (measurable_neg : Measurable (Neg.neg : Point d → Point d)) hC.1.measurableSet
  rw [ht,Measure.map_neg_eq_self] at he
  rw [uniformOn,Measure.map_smul,← he]

lemma uniform_flip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    {g : Point d → E} (hg : Continuous g) :
    (∫ x, g (-x) ∂uniformOn C) = ∫ x, g x ∂uniformOn C := by
  rw [← integral_map (measurable_neg : Measurable (Neg.neg : Point d → Point d)).aemeasurable
    hg.aestronglyMeasurable,uniform_neg hC hs]

lemma uniform_center (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C) :
    (∫ x, x ∂uniformOn C) = 0 := by
  have h := uniform_flip hC hs (show Continuous (fun x : Point d => x) from continuous_id)
  rw [integral_neg] at h
  ext i
  have he := congrArg (fun v : Point d => v i) h
  change -((∫ x, x ∂uniformOn C) i) = (∫ x, x ∂uniformOn C) i at he
  change (∫ x, x ∂uniformOn C) i = 0
  linarith

/-- Each row may have a different bounded continuous observable. -/
lemma uniform_rows (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hm : 2 ≤ m) (w : Fin m → Test d) (b : ℝ)
    (h : ∀ u : Fin m → Point d, (∀ i, u i ∈ C) → ∑ i, u i = 0 → b ≤ ∑ i, w i (u i)) :
    b ≤ ∑ i, ∫ y, w i y ∂uniformOn C := by
  obtain ⟨π,hπ,hmap,hz⟩ := FinanceSharp.all_counts hC hs m hm
  have hsupp : ∀ᵐ u ∂π, ∀ i, u i ∈ C := by
    apply ae_all_iff.mpr
    intro i
    have hi : ∀ᵐ y ∂π.map (fun u => u i), y ∈ C := by rw [hmap]; exact uniform_mem hC
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hi
  have hi (i : Fin m) : Integrable (fun u : Fin m → Point d => w i (u i)) π :=
    ((w i).compContinuous ⟨_, continuous_apply i⟩).integrable π
  have hu (i : Fin m) : (∫ u, w i (u i) ∂π) = ∫ y, w i y ∂uniformOn C := by
    rw [← hmap i,integral_map (measurable_pi_apply i).aemeasurable
      (w i).continuous.aestronglyMeasurable]
  have hb : (∫ _, b ∂π) ≤ ∫ u, ∑ i, w i (u i) ∂π :=
    integral_mono_ae (integrable_const _) (integrable_finsetSum _ (fun i _ => hi i))
      ((hsupp.and hz).mono fun u hu' => h u hu'.1 hu'.2)
  rw [integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun i _ => hi i)] at hb
  simpa only [hu] using hb

lemma uniform_repeat (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hm : 2 ≤ m) (f : Test d) (b : ℝ)
    (h : ∀ u : Fin m → Point d, (∀ i, u i ∈ C) → ∑ i, u i = 0 → b ≤ ∑ i, f (u i)) :
    b ≤ m * ∫ y, f y ∂uniformOn C := by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    uniform_rows hC hs hm (fun _ => f) b h

/- Adapted from EmpiricalCoupling.mix_add and mix_all_of_window, with a fixed sum. -/
/-- Concatenation of two jointly sampled blocks. -/
theorem Joint.add {m : ℕ}
    (h : Joint n ν) (g : Joint m ν) :
    Joint (n+m) ν := by
  obtain ⟨μ, hp, hμ, hs⟩ := h
  obtain ⟨ρ, hq, hρ, ht⟩ := g
  let A : ((Fin n → Point d) × (Fin m → Point d)) → Fin (n+m) → Point d :=
    fun z => Fin.append z.1 z.2
  have hA : Measurable A := by
    apply measurable_pi_lambda
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Function.comp_def, A, Fin.append_left] using (measurable_pi_apply j).comp
        (measurable_fst (α := Fin n → Point d) (β := Fin m → Point d))
    · simpa only [Function.comp_def, A, Fin.append_right] using (measurable_pi_apply j).comp
        (measurable_snd (α := Fin n → Point d) (β := Fin m → Point d))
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
    simp only [A, Fin.sum_univ_add, Fin.append_left, Fin.append_right, hz, hz', zero_add]

theorem joint_all_of_window {b : ℕ} (hb : 0 < b)
    (h : ∀ n, b ≤ n → n < 2*b → Joint n ν) :
    ∀ n, b ≤ n → Joint n ν := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n < 2*b
    · exact h n hn hsmall
    · have h₁ := h b le_rfl (by omega)
      have h₂ := ih (n-b) (by omega) (by omega)
      simpa only [Nat.add_sub_of_le hn] using Joint.add h₁ h₂

end OddCritical
