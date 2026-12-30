import NineGeometry
import NineCharge

/-! A robust nine-copy theorem. The lower bound is an inequality of measures
and permits a singular remainder with the same centroid. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Nine

variable {P : Set E} {ν : Measure E} {n : ℕ}

theorem robust_joint (hp : IsPentagon P) (hn : 9 ≤ n)
    [IsProbabilityMeasure ν] (hs : ∀ᵐ x ∂ν, x ∈ P)
    (hc : (∫ x, x ∂ν) = centroid P)
    (hdom : ENNReal.ofReal (35 / (4 * (n:ℝ))) • uniformOn P ≤ ν) :
    ∃ μ : Measure (Fin n → E), IsProbabilityMeasure μ ∧
      (∀ i, μ.map (fun x => x i) = ν) ∧ ∀ᵐ x ∂μ, ∑ i, x i = n • centroid P := by
  let _ : NeZero n := ⟨by omega⟩
  refine joint_of_pass hp ?_ (fun f => on_support hp hs (map_continuous f))
  by_contra bad
  obtain ⟨A,f,M,h⟩ := deficit hp hs hc hdom bad
  exact area_alternative hn h.scarce

theorem robust (hp : IsPentagon P) (hn : 9 ≤ n)
    [IsProbabilityMeasure ν] (hs : ∀ᵐ x ∂ν, x ∈ P)
    (hc : (∫ x, x ∂ν) = centroid P)
    (hdom : ENNReal.ofReal (35 / (4 * (n:ℝ))) • uniformOn P ≤ ν) :
    OMA.S_finance_convex_body_complete_mixability.CompletelyMixable n ν := by
  obtain ⟨μ,hμ,h₁,h₂⟩ := robust_joint hp hn hs hc hdom
  exact ⟨μ,hμ,h₁,_,h₂⟩

theorem uniform_dominates (P : Set E) (hn : 9 ≤ n) :
    ENNReal.ofReal (35 / (4 * (n:ℝ))) • uniformOn P ≤ uniformOn P := by
  have hn' : (9:ℝ) ≤ n := by exact_mod_cast hn
  have hc : ENNReal.ofReal (35 / (4 * (n:ℝ))) ≤ 1 := by
    rw [ENNReal.ofReal_le_one,div_le_one (by linarith)]
    linarith
  refine Measure.le_iff.mpr ?_
  intro S _
  rw [Measure.smul_apply,smul_eq_mul]
  exact mul_le_of_le_one_left zero_le hc

theorem uniform_joint (hp : IsPentagon P) (hn : 9 ≤ n) : Mix P n := by
  let _ := uniform_probability hp
  exact robust_joint hp hn (Pair.uniform_ae hp) rfl (uniform_dominates P hn)

theorem nine (hp : IsPentagon P) : Published P 9 :=
  (published_iff hp 9).mpr (uniform_joint hp le_rfl)

open OMA.S_finance_convex_body_complete_mixability in
theorem from_nine (K : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) (hb : IsConvexBody K)
    (he : (K.extremePoints ℝ).ncard = 5) (hn : 9 ≤ n) :
    CompletelyMixable n (OMA.S_finance_convex_body_complete_mixability.uniformOn K) := by
  have hp : IsPentagon K := ⟨hb.1,hb.2.1,hb.2.2,he⟩
  exact (published_iff hp n).mpr (uniform_joint hp hn)

theorem joint_nine (K : Set E) (n : ℕ) (hp : IsPentagon K) (hn : 9 ≤ n) :
    ∃ μ : Measure (Fin n → E), IsProbabilityMeasure μ ∧
      (∀ i : Fin n, μ.map (fun x => x i) = (volume K)⁻¹ • volume.restrict K) ∧
      ∀ᵐ x ∂μ, ∑ i, x i = n • (∫ y, y ∂((volume K)⁻¹ • volume.restrict K)) :=
  uniform_joint hp hn

end PentMix.Table.Nine
