import TrimMask
import TrimPositive
import PairLimit
open PentMix PentMix.Table.LocalAreas
namespace PentMix.Table.Trim

theorem strict_limit :
    IsPentagon K ∧ Published K 4 ∧ ¬ Good K 2 ∧ ¬ Pair.Two K 2 :=
  ⟨pent,four,not_good_four,fun h => not_good_four (from_two pent h)⟩

theorem two_counts :
    ∀ k ∈ Set.Icc (1:ℕ) 2, ∃ P, IsPentagon P ∧ Published P (k+2) ∧ ¬ Good P k := by
  rintro k ⟨hk,hk'⟩
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · exact ⟨Five.Sample.K,Five.Sample.ordered.isPentagon,Five.Sample.every 3 (by decide),
      Five.Sample.PairLimit.obstruction⟩
  exact ⟨K,pent,four,not_good_four⟩

#print Hits
#print mask
#check hit_bound
#check bounded
#check strict_limit
#check two_counts
#print axioms hit_bound
#print axioms ordered
#print axioms area
#print axioms mean
#print axioms contacts
#print axioms mask_small
#print axioms hits
#print axioms bounded
#print axioms four
#print axioms not_good_four
#print axioms strict_limit
#print axioms two_counts
end PentMix.Table.Trim
