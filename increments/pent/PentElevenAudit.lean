import PentEleven

open OMA.S_finance_convex_body_complete_mixability

example : ∀ (K : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ),
    IsConvexBody K → (K.extremePoints ℝ).ncard = 5 → 11 ≤ n →
    CompletelyMixable n (OMA.S_finance_convex_body_complete_mixability.uniformOn K) :=
  PentMix.Table.Reserve.eleven

#print axioms PentMix.SymmetricTest.compact_test
#check @PentMix.Table.Reserve.triple_integral
#check @PentMix.Table.Reserve.odd_cost
#check @PentMix.Table.Reserve.odd_bound
#check @PentMix.Table.Reserve.at_least_eleven
#check @PentMix.Table.Reserve.eleven

#print axioms PentMix.Table.Reserve.triple_integral
#print axioms PentMix.Table.Reserve.odd_cost
#print axioms PentMix.Table.Reserve.odd_bound
#print axioms PentMix.Table.Reserve.at_least_eleven
#print axioms PentMix.Table.Reserve.eleven
