import PerimeterLimit

/- The ordinary Borel spaces and the product of the two one-dimensional
   Lebesgue measures are the Mathlib instances on the displayed types.
   The infimum below unfolds the Minkowski functional of the original D. -/
noncomputable section
open MeasureTheory
namespace GaugePlane

theorem main (D : Set (ℝ × ℝ)) (hcompact : IsCompact D) (hconvex : Convex ℝ D)
    (hzero : (0 : ℝ × ℝ) ∈ interior D) :
    let p := fun x : ℝ × ℝ => sInf {t : ℝ | 0 < t ∧ ∃ y ∈ D, t • y = x}
    let C := {x : ℝ × ℝ | p x + p (-x) ≤ 2}
    ∃ π : Measure (Fin 3 → ℝ × ℝ), IsProbabilityMeasure π ∧
      (∀ i : Fin 3, π.map (fun v => v i) = (volume C)⁻¹ • volume.restrict C) ∧
      ∀ᵐ v ∂π, v 0 + v 1 + v 2 = 0 ∧ p (v 0) + p (v 1) + p (v 2) = 2 := by
  obtain ⟨π,hπ,hm,hs⟩ := (shape_gauge hcompact hconvex hzero).solves
  refine ⟨π,hπ,hm,?_⟩
  filter_upwards [hs] with v hv
  have h₁ := hv.1
  have h₂ := hv.2
  rw [Fin.sum_univ_three] at h₁ h₂
  exact ⟨h₁,h₂⟩

end GaugePlane
