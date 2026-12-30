import CornerAllBase
import CornerAllEdges
import CornerAllAmounts

noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Corner.CornerAll
open Vary Vary.Block Bi
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem witness : Farkas geom packet :=
  ⟨sound,positive,nonneg,okA,okB,okC,rows,amounts,goal_nn,verify_edges⟩

theorem rectangle : Patch sRange.low sRange.high rRange.low rRange.high :=
  witness.patch fits

theorem full : Patch 0 1 0 1 := by
  simpa [sRange,rRange,Span.low,Span.high] using rectangle

theorem corner_three : SkewFiveGlobal.Corner := whole full

theorem paired {P : Set E} (hp : IsPentagon P) {a b c d e : E}
    (hc : Cycle P a b c d e) (he : Skew.Pairs a b c d e) (n : ℕ) (hn : 3 ≤ n) :
    OMA.S_finance_convex_body_complete_mixability.CompletelyMixable n
      (OMA.S_finance_convex_body_complete_mixability.uniformOn P) :=
  all_pairs full hp hc he n hn

theorem paired_joint {P : Set E} (hp : IsPentagon P) {a b c d e : E}
    (hc : Cycle P a b c d e) (he : Skew.Pairs a b c d e) (n : ℕ) (hn : 3 ≤ n) :
    ∃ μ : Measure (Fin n → E), IsProbabilityMeasure μ ∧
      (∀ j, μ.map (fun x => x j) = (volume P)⁻¹ • volume.restrict P) ∧
      ∀ᵐ x ∂μ, ∑ j, x j = n • (∫ y, y ∂((volume P)⁻¹ • volume.restrict P)) :=
  (published_iff hp n).mp (paired hp hc he n hn)

end PentMix.Table.Param.Corner.CornerAll
