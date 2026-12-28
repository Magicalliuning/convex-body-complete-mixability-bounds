import RegularRange
import Triangle
import Heptagon

/-! Complete mixability of the normalized area of every nondegenerate
regular polygon in the Euclidean plane. Arbitrary centre, inradius,
first normal angle and number of copies at least three. -/
noncomputable section
open MeasureTheory
namespace RegularMix
open Rest

theorem unit_all (k n : ℕ) (hk : 3 ≤ k) (hn : 3 ≤ n) (θ : ℝ) :
    Joint (polygon k 0 1 θ) n 0 := by
  by_cases h3 : k = 3
  · subst k
    exact from_window hn (three_large le_rfl (Or.inl rfl) θ)
      (Triangular.triangle4 θ) (Triangular.triangle5 θ)
  by_cases h7 : k = 7
  · subst k
    by_cases h8 : n = 8
    · subst n; exact heptagon8 θ
    exact from_window hn (heptagon3 θ) (heptagon4 θ) (heptagon5 θ)
  exact unit_range (by omega) h7 hn θ

/-- The area is positive and finite, its probability has a finite first
moment equal to c, and one joint law realizes all the specified marginals
and their almost sure sum. -/
theorem regularAll (k n : ℕ) (hk : 3 ≤ k) (hn : 3 ≤ n) (c : E)
    (r θ : ℝ) (hr : 0 < r) :
    AreaOK (polygon k c r θ) ∧
    Integrable (fun x : E => x) (uniformOn (polygon k c r θ)) ∧
    (∫ x : E, x ∂uniformOn (polygon k c r θ)) = c ∧
    Joint (polygon k c r θ) n ((n : ℝ) • c) :=
  all_from_unit hk hn c hr θ (unit_all k n hk hn θ)

theorem regularAll_spec : RegularAllSpec := regularAll

theorem regularAll_joint (k n : ℕ) (hk : 3 ≤ k) (hn : 3 ≤ n) (c : E)
    (r θ : ℝ) (hr : 0 < r) : Joint (polygon k c r θ) n ((n : ℝ) • c) :=
  (regularAll k n hk hn c r θ hr).2.2.2

theorem regularAll_borel (k n : ℕ) (hk : 3 ≤ k) (hn : 3 ≤ n) (c : E)
    (r θ : ℝ) (hr : 0 < r) :
    AreaOK (polygon k c r θ) ∧
    (∫ x : E, x ∂uniformOn (polygon k c r θ)) = c ∧
    ∃ μ : Measure (Fin n → E), IsProbabilityMeasure μ ∧
      (∀ (i : Fin n) (B : Set E), MeasurableSet B →
        μ {x | x i ∈ B} = volume (B ∩ polygon k c r θ) / volume (polygon k c r θ)) ∧
      ∀ᵐ x ∂μ, ∑ i : Fin n, x i = (n:ℝ) • c := by
  obtain ⟨ha, _, hc, μ, hμ, he, hz⟩ := regularAll k n hk hn c r θ hr
  refine ⟨ha, hc, μ, hμ, ?_, hz⟩
  intro i B hB
  change μ ((fun x => x i) ⁻¹' B) = _
  rw [← Measure.map_apply (measurable_pi_apply i) hB, he i, uniformOn,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB, div_eq_mul_inv, mul_comm]

theorem full_package :
    (Pentagon4Spec ∧ Heptagon4Spec ∧ Heptagon5Spec ∧ Heptagon8Spec) ∧ RegularAllSpec :=
  ⟨directClaims,regularAll_spec⟩

end RegularMix
end
