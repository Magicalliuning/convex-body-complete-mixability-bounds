import PentTen

open OMA.S_finance_convex_body_complete_mixability

example : ∀ (K : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ),
    IsConvexBody K → (K.extremePoints ℝ).ncard = 5 → 10 ≤ n →
    CompletelyMixable n (OMA.S_finance_convex_body_complete_mixability.uniformOn K) :=
  PentMix.Table.Reserve.at_least_ten

#check @PentMix.Table.Reserve.cost_bound
#check @PentMix.Table.Reserve.price_point
#check @PentMix.Table.Reserve.no_hit
#check @PentMix.Table.Reserve.weights_suffice
#check @PentMix.Table.Reserve.cover_ten
#check @PentMix.Table.Reserve.ten
#check @PentMix.Table.Reserve.at_least_ten

#print axioms PentMix.Table.Reserve.cost_bound
#print axioms PentMix.Table.Reserve.price_point
#print axioms PentMix.Table.Reserve.no_hit
#print axioms PentMix.Table.Reserve.weights_suffice
#print axioms PentMix.Table.Reserve.cover_ten
#print axioms PentMix.Table.Reserve.ten
#print axioms PentMix.Table.Reserve.at_least_ten
