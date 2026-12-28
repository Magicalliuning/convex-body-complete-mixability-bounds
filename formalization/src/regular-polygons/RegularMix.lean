import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Closed regular polygons and exact joint laws in the Euclidean plane. -/
noncomputable section
open MeasureTheory
namespace RegularMix

abbrev E := EuclideanSpace ℝ (Fin 2)

/-- `θ` is the angle of the first outward unit normal. -/
def angle (k : ℕ) (θ : ℝ) (j : Fin k) : ℝ :=
  θ + 2 * Real.pi * (j.val : ℝ) / (k : ℝ)

/-- For `k ≥ 3` and `r > 0` the closed regular polygon of centre `z`
and inradius `r`, including its interior. -/
def polygon (k : ℕ) (z : E) (r θ : ℝ) : Set E :=
  {x | ∀ j : Fin k, (x 0 - z 0) * Real.cos (angle k θ j) +
    (x 1 - z 1) * Real.sin (angle k θ j) ≤ r}

def uniformOn (P : Set E) : Measure E :=
  (volume P)⁻¹ • (volume.restrict P)

def AreaOK (P : Set E) : Prop :=
  MeasurableSet P ∧ 0 < volume P ∧ volume P < ⊤

/-- One probability measure on the full vector of outputs. -/
def Joint (P : Set E) (n : ℕ) (s : E) : Prop :=
  ∃ μ : Measure (Fin n → E), IsProbabilityMeasure μ ∧
    (∀ i : Fin n, μ.map (fun x => x i) = uniformOn P) ∧
    ∀ᵐ x ∂μ, ∑ i : Fin n, x i = s

theorem polygon_closed (k : ℕ) (z : E) (r θ : ℝ) :
    IsClosed (polygon k z r θ) := by
  unfold polygon
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const

theorem polygon_measurable (k : ℕ) (z : E) (r θ : ℝ) :
    MeasurableSet (polygon k z r θ) :=
  (polygon_closed k z r θ).measurableSet

end RegularMix
