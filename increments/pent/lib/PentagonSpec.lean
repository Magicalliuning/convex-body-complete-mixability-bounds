import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Set.Card

/-! The normalized area and joint-law interface follow the Left to Solve
statement by @nlhoahiep. The additional condition counts the extreme
points of the body itself. -/
noncomputable section
open MeasureTheory
namespace PentMix

abbrev E := EuclideanSpace ℝ (Fin 2)

def IsPentagon (P : Set E) : Prop :=
  IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty ∧ (P.extremePoints ℝ).ncard = 5

def uniformOn (P : Set E) : Measure E :=
  (volume P)⁻¹ • volume.restrict P

def centroid (P : Set E) : E := ∫ x, x ∂uniformOn P

def Joint (P : Set E) (n : ℕ) (s : E) : Prop :=
  ∃ μ : Measure (Fin n → E), IsProbabilityMeasure μ ∧
    (∀ i : Fin n, μ.map (fun x => x i) = uniformOn P) ∧
    ∀ᵐ x ∂μ, ∑ i : Fin n, x i = s

def Mix (P : Set E) (n : ℕ) : Prop := Joint P n (n • centroid P)

def Claim : Prop := ∀ (P : Set E), IsPentagon P → ∀ n : ℕ, 3 ≤ n → Mix P n

theorem area_pos {P : Set E} (h : IsPentagon P) : 0 < volume P :=
  lt_of_lt_of_le (isOpen_interior.measure_pos volume h.2.2.1) (measure_mono interior_subset)

theorem uniform_probability {P : Set E} (h : IsPentagon P) :
    IsProbabilityMeasure (uniformOn P) := by
  constructor
  rw [uniformOn, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (area_pos h).ne' h.1.measure_lt_top.ne

end PentMix
