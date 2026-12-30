import PentOddReserve

/- The area condition below is purely geometric. The last two, three or four
entries may be sampled in a single centrally symmetric intersection. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Nine
open Pair Slide

structure Scarce (P : Set E) (n : ℕ) (A : Finset E) : Prop where
  hp : IsPentagon P
  pts : Contacts P A
  loss : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ i j k r : ℕ, 2 ≤ r → r ≤ 4 → i+j+k+r=n →
    ∀ s : E, i • a + j • b + k • c + ((r:ℝ)/2) • s = n • centroid P →
      (35/4:ℝ) * volume.real (lens P s) < (r:ℝ) * volume.real P

end PentMix.Table.Nine
