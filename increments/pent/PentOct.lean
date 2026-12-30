import OctGeometry
import OctCharge

/-! A robust eight-copy theorem. The lower bound is an inequality of measures
and permits a singular remainder with the same centroid. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Eight
open PentMix.Table.Nine (joint_of_pass on_support)

variable {P : Set E} {ν : Measure E} {n : ℕ}

theorem robust_joint (hp : IsPentagon P) (hn : 8 ≤ n)
    [IsProbabilityMeasure ν] (hs : ∀ᵐ x ∂ν, x ∈ P)
    (hc : (∫ x, x ∂ν) = centroid P)
    (hdom : ENNReal.ofReal (8 / (n:ℝ)) • uniformOn P ≤ ν) :
    ∃ μ : Measure (Fin n → E), IsProbabilityMeasure μ ∧
      (∀ i, μ.map (fun x => x i) = ν) ∧ ∀ᵐ x ∂μ, ∑ i, x i = n • centroid P := by
  let _ : NeZero n := ⟨by omega⟩
  refine joint_of_pass hp ?_ (fun f => on_support hp hs (map_continuous f))
  by_contra bad
  obtain ⟨A,f,M,h⟩ := deficit hp hs hc hdom bad
  exact area_alternative hn h.scarce

theorem robust (hp : IsPentagon P) (hn : 8 ≤ n)
    [IsProbabilityMeasure ν] (hs : ∀ᵐ x ∂ν, x ∈ P)
    (hc : (∫ x, x ∂ν) = centroid P)
    (hdom : ENNReal.ofReal (8 / (n:ℝ)) • uniformOn P ≤ ν) :
    OMA.S_finance_convex_body_complete_mixability.CompletelyMixable n ν := by
  obtain ⟨μ,hμ,h₁,h₂⟩ := robust_joint hp hn hs hc hdom
  exact ⟨μ,hμ,h₁,_,h₂⟩

theorem uniform_dominates (P : Set E) (hn : 8 ≤ n) :
    ENNReal.ofReal (8 / (n:ℝ)) • uniformOn P ≤ uniformOn P := by
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hc : ENNReal.ofReal (8 / (n:ℝ)) ≤ 1 := by
    rw [ENNReal.ofReal_le_one,div_le_one (by linarith)]
    linarith
  refine Measure.le_iff.mpr ?_
  intro S _
  rw [Measure.smul_apply,smul_eq_mul]
  exact mul_le_of_le_one_left zero_le hc

theorem uniform_joint (hp : IsPentagon P) (hn : 8 ≤ n) : Mix P n := by
  let _ := uniform_probability hp
  exact robust_joint hp hn (Pair.uniform_ae hp) rfl (uniform_dominates P hn)

theorem eight (hp : IsPentagon P) : Published P 8 :=
  (published_iff hp 8).mpr (uniform_joint hp le_rfl)

open OMA.S_finance_convex_body_complete_mixability in
theorem from_eight (K : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) (hb : IsConvexBody K)
    (he : (K.extremePoints ℝ).ncard = 5) (hn : 8 ≤ n) :
    CompletelyMixable n (OMA.S_finance_convex_body_complete_mixability.uniformOn K) := by
  have hp : IsPentagon K := ⟨hb.1,hb.2.1,hb.2.2,he⟩
  exact (published_iff hp n).mpr (uniform_joint hp hn)

theorem joint_eight (K : Set E) (n : ℕ) (hp : IsPentagon K) (hn : 8 ≤ n) :
    ∃ μ : Measure (Fin n → E), IsProbabilityMeasure μ ∧
      (∀ i : Fin n, μ.map (fun x => x i) = (volume K)⁻¹ • volume.restrict K) ∧
      ∀ᵐ x ∂μ, ∑ i, x i = n • (∫ y, y ∂((volume K)⁻¹ • volume.restrict K)) :=
  uniform_joint hp hn

/-- Arbitrary same-centroid contamination with mass up to 1 - 8/n. -/
theorem mixture (hp : IsPentagon P) (hn : 8 ≤ n)
    [IsProbabilityMeasure ν] (hs : ∀ᵐ x ∂ν, x ∈ P) (hc : (∫ x, x ∂ν) = centroid P)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 - 8/(n:ℝ)) :
    ∃ μ : Measure (Fin n → E), IsProbabilityMeasure μ ∧
      (∀ i, μ.map (fun x => x i) = ENNReal.ofReal (1-t) • uniformOn P + ENNReal.ofReal t • ν) ∧
      ∀ᵐ x ∂μ, ∑ i, x i = n • centroid P := by
  have ht1 : 0 ≤ 1-t := by linarith only [ht',show 0 ≤ 8/(n:ℝ) by positivity]
  let μ := ENNReal.ofReal (1-t) • uniformOn P + ENNReal.ofReal (t) • ν
  let _ := uniform_probability hp
  let _ : IsProbabilityMeasure μ := by
    constructor
    simp only [μ,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,
      ← ENNReal.ofReal_add ht1 ht,
      show (1-t:ℝ) + t = 1 by ring,ENNReal.ofReal_one]
  have hm : ∀ᵐ x ∂μ, x ∈ P := by
    unfold μ
    rw [ae_iff,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
      ae_iff.mp (Pair.uniform_ae hp),ae_iff.mp hs,smul_zero,smul_zero,add_zero]
  have he : (∫ x, x ∂μ) = centroid P := by
    have hU : Integrable (fun x : E => x) (uniformOn P) := integrable_unif hp continuous_id
    have hν : Integrable (fun x : E => x) ν := on_support hp hs continuous_id
    unfold μ
    rw [integral_add_measure (hU.smul_measure ENNReal.ofReal_ne_top)
      (hν.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_ofReal ht1,ENNReal.toReal_ofReal ht,hc]
    change (1-t:ℝ) • centroid P + (t:ℝ) • centroid P = centroid P
    rw [← add_smul,show (1-t:ℝ)+t=1 by ring,one_smul]
  refine robust_joint hp hn hm he ?_
  change ENNReal.ofReal (8/(n:ℝ)) • uniformOn P ≤ μ
  unfold μ
  refine Measure.le_iff.mpr ?_
  intro B _
  rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact le_add_right (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (by linarith only [ht'])) zero_le)

theorem one_ninth (hp : IsPentagon P) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ x ∂ν, x ∈ P) (hc : (∫ x, x ∂ν) = centroid P) :
    OMA.S_finance_convex_body_complete_mixability.CompletelyMixable 9
      (ENNReal.ofReal (8/9) • uniformOn P + ENNReal.ofReal (1/9) • ν) := by
  obtain ⟨μ,hμ,hm,hg⟩ := mixture hp (n:=9) (by decide) hs hc (t:=1/9) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-1/9=8/9 by norm_num] at hm
  exact ⟨μ,hμ,hm,_,hg⟩

end PentMix.Table.Eight
