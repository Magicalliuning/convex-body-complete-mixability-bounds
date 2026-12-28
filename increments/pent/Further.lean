import FiveReduction
import Distribution

namespace PentMix
open Table Table.Five

/-- Only algebra, convex membership and five auxiliary real coefficients occur. -/
def Feasible (P : Set E) (a b c d x : E) : Prop :=
  ∃ s ∈ P, ∃ p ∈ Set.Icc (0:ℝ) 1, ∃ q ∈ Set.Icc (0:ℝ) 1,
    det a b s ≠ 0 ∧ det c d s ≠ 0 ∧ moved a d s p q = x ∧
    ∃ k : Split, ∃ L, (k.weights a b c d s x p q).ready L

theorem feasible_five {P : Set E} {a b c d x : E} (hp : IsPentagon P)
    (hc : Cycle P a b c d x) (h : Feasible P a b c d x) : Published P 5 := by
  obtain ⟨s,hs,p,hp',q,hq,hi,hj,ht,k,L,hm⟩ := h
  exact (published_iff hp 5).mpr (split_five hp hc hs hp' hq hi hj ht k hm)

def UncoveredFive (P : Set E) : Prop :=
  ∀ a b c d x, Cycle P a b c d x →
    a+b+c+d+x ≠ 5 • centroid P ∧ ¬ Feasible P a b c d x

theorem further : AllPentagons ↔ ∀ P, IsPentagon P →
    Mix P 3 ∧ Mix P 4 ∧ (UncoveredFive P → Mix P 5) := by
  rw [three_counts]
  constructor
  · intro h P hp
    exact ⟨(h P hp).1,(h P hp).2.1,fun _ => (h P hp).2.2⟩
  intro h P hp
  obtain ⟨h3,h4,h5⟩ := h P hp
  refine ⟨h3,h4,?_⟩
  by_contra hn
  apply hn
  apply h5
  intro a b c d x hc
  exact ⟨fun he => hn (Centered.five ⟨hc,he⟩ hp),
    fun ht => hn ((published_iff hp 5).mp (feasible_five hp hc ht))⟩

end PentMix
