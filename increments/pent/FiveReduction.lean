import Statement
import VertexMean

namespace PentMix
open Table Table.Five

theorem five_of_vertex_average {P : Set E} {a b c d e : E} (hp : IsPentagon P)
    (h : Cycle P a b c d e) (hc : a+b+c+d+e = 5 • centroid P) :
    Published P 5 := (published_iff hp 5).mpr (Centered.five ⟨h,hc⟩ hp)

theorem remaining :
    AllPentagons ↔ ∀ (P : Set E), IsPentagon P → ∀ a b c d e, Cycle P a b c d e →
      Mix P 3 ∧ Mix P 4 ∧ (a+b+c+d+e ≠ 5 • centroid P → Mix P 5) := by
  rw [three_counts]
  constructor
  · intro h P hp _ _ _ _ _ _
    exact ⟨(h P hp).1,(h P hp).2.1,fun _ => (h P hp).2.2⟩
  intro h P hp
  obtain ⟨a,b,c,d,e,hc⟩ := exists_cycle hp
  obtain ⟨h3,h4,h5⟩ := h P hp a b c d e hc
  refine ⟨h3,h4,?_⟩
  by_cases he : a+b+c+d+e = 5 • centroid P
  · exact Centered.five ⟨hc,he⟩ hp
  exact h5 he

end PentMix
