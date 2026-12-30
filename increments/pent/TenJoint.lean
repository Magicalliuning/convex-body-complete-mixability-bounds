import PentTen
open MeasureTheory
namespace IndependentPentagon
theorem ten_explicit (K : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ)
    (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    (he : (K.extremePoints ℝ).ncard = 5) (hn : 10 ≤ n) :
    ∃ μ : Measure (Fin n → EuclideanSpace ℝ (Fin 2)), IsProbabilityMeasure μ ∧
      (∀ i : Fin n, μ.map (fun x => x i) = (volume K)⁻¹ • volume.restrict K) ∧
      ∀ᵐ x ∂μ, ∑ i, x i =
        n • (∫ y, y ∂((volume K)⁻¹ • volume.restrict K)) := by
  have hp : PentMix.IsPentagon K := ⟨hc,hv,hi,he⟩
  exact (PentMix.published_iff hp n).mp
    (PentMix.Table.Reserve.at_least_ten K n ⟨hc,hv,hi⟩ he hn)

example (K : Set (EuclideanSpace ℝ (Fin 2)))
    (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    (he : (K.extremePoints ℝ).ncard = 5) : PentMix.Mix K 10 :=
  ten_explicit K 10 hc hv hi he le_rfl

#print axioms IndependentPentagon.ten_explicit
#print axioms PentMix.Table.Reserve.at_least_ten
#print axioms PentMix.Table.Reserve.at_least_ten
#print axioms PentMix.Table.Reserve.ten
#print axioms PentMix.SymmetricTest.compact_test
end IndependentPentagon
