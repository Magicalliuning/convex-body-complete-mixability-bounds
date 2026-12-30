import PentTwelve

open OMA.S_finance_convex_body_complete_mixability

example : ∀ (K : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ),
    IsConvexBody K → (K.extremePoints ℝ).ncard = 5 → 12 ≤ n →
    CompletelyMixable n (OMA.S_finance_convex_body_complete_mixability.uniformOn K) :=
  PentMix.Table.Reserve.twelve

#check @PentMix.Table.Reserve.copies
#check @PentMix.Table.Reserve.append_packet
#check @PentMix.Table.Reserve.pair_cost
#check @PentMix.Table.Reserve.repeat_bound
#check @PentMix.Table.Reserve.combo
#check @PentMix.Table.Reserve.round
#check @PentMix.Table.Reserve.at_least_twelve
#check @PentMix.Table.Reserve.twelve

#print axioms PentMix.Table.Reserve.copies
#print axioms PentMix.Table.Reserve.append_packet
#print axioms PentMix.Table.Reserve.pair_cost
#print axioms PentMix.Table.Reserve.repeat_bound
#print axioms PentMix.Table.Reserve.combo
#print axioms PentMix.Table.Reserve.round
#print axioms PentMix.Table.Reserve.at_least_twelve
#print axioms PentMix.Table.Reserve.twelve
