import SkewEither
import PentTen

/-! Every pentagon with two parallel pairs admits each count n ≥ 8. -/
noncomputable section
open Set
namespace PentMix.Table.Param.SkewEither
open PentMix PentMix.Table PentMix.Table.Param

open OMA.S_finance_convex_body_complete_mixability in
theorem from_eight (P : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ)
    (hp : IsConvexBody P) (he : (P.extremePoints ℝ).ncard = 5)
    {a b c d e : E} (h : Cycle P a b c d e)
    (hs : Skew.Pairs a b c d e) (hn : 8 ≤ n) :
    CompletelyMixable n (OMA.S_finance_convex_body_complete_mixability.uniformOn P) := by
  rcases le_or_gt 10 n with h₁ | h₁
  · exact Reserve.at_least_ten P n hp he h₁
  exact parallel_counts ⟨hp.1,hp.2.1,hp.2.2,he⟩ h hs n (by omega)

end PentMix.Table.Param.SkewEither
