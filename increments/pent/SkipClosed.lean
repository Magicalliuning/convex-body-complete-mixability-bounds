import SkipContinuous

/-! Relative closedness of the exact, vector-valued feasible set. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Skip
variable {q : Par} {n : ℕ}

def low (n : ℕ) (f : C(E,ℝ)) : Set Par :=
  {q | ∃ u : Fin n → Weight,
    (∑ i, pick q (u i)) = n • mean q ∧ ∑ i, f (pick q (u i)) ≤ 0}

lemma closed_low (n : ℕ) (f : C(E,ℝ)) : IsClosed (low n f) := by
  let V := Par × (Fin n → Weight)
  let F (i : Fin n) (v : V) := pick v.1 (v.2 i)
  have hc (i : Fin n) : Continuous (F i) :=
    cont_pick continuous_fst ((continuous_apply i).comp continuous_snd)
  let B : Set V := {v | ∑ i, F i v = n • mean v.1} ∩ {v | ∑ i, f (F i v) ≤ 0}
  have hb : IsClosed B := by
    apply IsClosed.inter
    · exact isClosed_eq (continuous_finsetSum _ (fun i _ => hc i))
        ((cont_mean.comp continuous_fst).const_smul n)
    · exact isClosed_le (continuous_finsetSum _ (fun i _ => (map_continuous f).comp (hc i)))
        continuous_const
  have he : low n f = Prod.fst '' B := by
    ext p
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨(p,u),hu,rfl⟩
    · rintro ⟨⟨p,u⟩,h,rfl⟩
      exact ⟨u,h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace B hb

lemma low_iff (h : Valid q) (n : ℕ) (f : C(E,ℝ)) :
    q ∈ low n f ↔ ∃ x ∈ Dual.slice n (body q) (n • centroid (body q)), ∑ i, f (x i) ≤ 0 := by
  constructor
  · rintro ⟨u,hs,he⟩
    rw [mean_eq h] at hs
    exact ⟨fun i => pick q (u i),⟨fun i => by rw [← range_pick]; exact mem_range_self _,hs⟩,he⟩
  · rintro ⟨x,⟨hx,hs⟩,he⟩
    have hl (i : Fin n) : ∃ w : Weight, pick q w = x i := by
      have hi := hx i
      rw [← range_pick] at hi
      exact hi
    choose u hu using hl
    refine ⟨u,?_,?_⟩
    · simp only [hu,mean_eq h,hs]
    · simpa only [hu] using he

def feasible (n : ℕ) : Set Par :=
  ⋂ f : C(E,ℝ), {q | 0 ≤ integral f q} ∪ low n f

lemma closed_feasible (n : ℕ) : IsClosed (feasible n) :=
  isClosed_iInter fun f => (isClosed_le continuous_const (cont_integral f)).union (closed_low n f)

lemma isPentagon (h : Valid q) : IsPentagon (body q) := Shape.ccw h |>.isPentagon

lemma uniform_mean (h : Valid q) (f : C(E,ℝ)) :
    (∫ x, f x ∂uniformOn (body q)) = (volume.real (body q))⁻¹ * integral f q := by
  rw [uniformOn,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,measureReal_def,integral_eq h]

lemma real_area_pos (h : Valid q) : 0 < volume.real (body q) :=
  ENNReal.toReal_pos (area_pos (isPentagon h)).ne' (isPentagon h).1.measure_lt_top.ne

theorem mix_iff [NeZero n] (h : Valid q) : Mix (body q) n ↔ q ∈ feasible n := by
  constructor
  · intro hj
    apply mem_iInter.mpr
    intro f
    by_cases hf : 0 ≤ integral f q
    · exact Or.inl hf
    right
    rw [low_iff h]
    obtain ⟨μ,hμ,hm,hs⟩ := hj
    have hu : ∀ᵐ y ∂uniformOn (body q), y ∈ body q :=
      Measure.ae_smul_measure (ae_restrict_mem (isPentagon h).1.measurableSet) _
    have hx : ∀ᵐ x ∂μ, ∀ i, x i ∈ body q := by
      refine ae_all_iff.mpr fun i => ae_of_ae_map (measurable_pi_apply i).aemeasurable ?_
      rw [hm]
      exact hu
    have hi (i : Fin n) : Integrable (fun x => f (x i)) μ := by
      have hh : Integrable f (μ.map (fun x => x i)) := by
        rw [hm]
        exact integrable_unif (isPentagon h) (map_continuous f)
      exact (integrable_map_measure hh.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp hh
    have he (i : Fin n) : (∫ x, f (x i) ∂μ) = ∫ y, f y ∂uniformOn (body q) := by
      rw [← hm i]
      exact (integral_map (μ := μ) (φ := fun x => x i) (f := f)
        (measurable_pi_apply i).aemeasurable (map_continuous f).aestronglyMeasurable).symm
    by_contra hno
    have hpt : 0 ≤ ∫ x, ∑ i, f (x i) ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [hx,hs] with x hmem hsum
      exact le_of_not_gt fun t => hno ⟨x,⟨hmem,hsum⟩,t.le⟩
    rw [integral_finsetSum _ (f := fun i (x : Fin n → E) => f (x i)) (fun i _ => hi i)] at hpt
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      uniform_mean h] at hpt
    exact hf (nonneg_of_mul_nonneg_right
      (nonneg_of_mul_nonneg_right hpt (Nat.cast_pos.mpr (NeZero.pos n))) (inv_pos.mpr (real_area_pos h)))
  · intro H
    apply Dual.joint_of_test (isPentagon h)
    intro f hf
    have hp := uniform_probability (isPentagon h)
    by_contra! hn
    let m := ∫ y, f y ∂uniformOn (body q)
    have hm : m < 0 := hn
    let g := f + ContinuousMap.const E (-m/2)
    have hg : (∫ y, g y ∂uniformOn (body q)) < 0 := by
      simp only [g,ContinuousMap.add_apply,ContinuousMap.const_apply]
      rw [integral_add (integrable_unif (isPentagon h) (map_continuous f)) (integrable_const _),
        integral_const,probReal_univ,one_smul]
      change m + -m/2 < 0
      linarith
    rcases mem_iInter.mp H g with hl | hl
    · rw [uniform_mean h] at hg
      exact (not_lt_of_ge (mul_nonneg (inv_pos.mpr (real_area_pos h)).le hl)) hg
    · obtain ⟨x,hx,he⟩ := (low_iff h n g).mp hl
      simp only [g,ContinuousMap.add_apply,ContinuousMap.const_apply,Finset.sum_add_distrib,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
      have hp' : 0 < (n:ℝ) * (-m/2) :=
        mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (by linarith)
      exact (not_le_of_gt (add_pos_of_nonneg_of_pos (hf _ hx) hp')) he

theorem mix_of_closure [NeZero n] {U : Set Par} (h : Valid q) (hc : q ∈ closure U)
    (ht : ∀ p ∈ U, Valid p ∧ Mix (body p) n) : Mix (body q) n := by
  apply (mix_iff h).mpr
  exact closure_minimal (fun p hp => (mix_iff (ht p hp).1).mp (ht p hp).2)
    (closed_feasible n) hc

end PentMix.Table.Skip
