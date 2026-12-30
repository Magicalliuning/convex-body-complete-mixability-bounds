import PentEleven
open MeasureTheory
namespace IndependentPentagon
theorem eleven_explicit (K : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ)
    (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    (he : (K.extremePoints ℝ).ncard = 5) (hn : 11 ≤ n) :
    ∃ μ : Measure (Fin n → EuclideanSpace ℝ (Fin 2)), IsProbabilityMeasure μ ∧
      (∀ i : Fin n, μ.map (fun x => x i) = (volume K)⁻¹ • volume.restrict K) ∧
      ∀ᵐ x ∂μ, ∑ i, x i =
        n • (∫ y, y ∂((volume K)⁻¹ • volume.restrict K)) := by
  have hp : PentMix.IsPentagon K := ⟨hc,hv,hi,he⟩
  exact (PentMix.published_iff hp n).mp
    (PentMix.Table.Reserve.eleven K n ⟨hc,hv,hi⟩ he hn)

example (K : Set (EuclideanSpace ℝ (Fin 2)))
    (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    (he : (K.extremePoints ℝ).ncard = 5) : PentMix.Mix K 11 :=
  eleven_explicit K 11 hc hv hi he le_rfl

#print axioms IndependentPentagon.eleven_explicit
#print axioms PentMix.Table.Reserve.eleven
#print axioms PentMix.Table.Reserve.at_least_eleven
#print axioms PentMix.Table.Reserve.odd_cost
#print axioms PentMix.SymmetricTest.compact_test
end IndependentPentagon
