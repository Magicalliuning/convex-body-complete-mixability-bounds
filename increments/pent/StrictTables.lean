import SimplexValues
import QuadBridge

/-! Consequences of the ten edge moments for arbitrary finite label sets. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Vary

variable {p : Corners} {n : ℕ} {F : C(E,ℝ)}

theorem Obstruction.no_rejection (h : Obstruction n F p) : ¬ Reject n p := by
  rintro ⟨_,r,e,he,ht⟩
  exact ht _ (force_values h.valid h.negative h.edges r e he)

/-- A single strictly ordered, centered pentagon must withstand all choices
of the sites. The original negative test can be recovered from its
obstruction, independently of any finite site selection. -/
theorem adverse_iff : ¬ AllPentagons ↔ ∃ n : ℕ, 3 ≤ n ∧ n ≤ 5 ∧
    ∃ p, ordered p ∧ center p = 0 ∧ ¬ Reject n p ∧ ¬ Published (polygon p) n := by
  constructor
  · intro h
    obtain ⟨n,hn,hu,F,p,hp⟩ := strict_iff.mp h
    let _ : NeZero n := ⟨by omega⟩
    exact ⟨n,hn,hu,p,hp.order,hp.zero,hp.no_rejection,hp.returns.2.2⟩
  rintro ⟨n,hn,_,p,ho,_,_,hf⟩ hall
  have hp := (valid_body ho).1
  exact hf (hall _ n ⟨hp.1,hp.2.1,hp.2.2.1⟩ hp.2.2.2 hn)

theorem solve_of_finite (h : ∀ n : ℕ, 3 ≤ n → n ≤ 5 → ∀ p,
    ordered p → center p = 0 → Reject n p) : AllPentagons := by
  by_contra hn
  obtain ⟨n,h₁,h₂,p,ho,hc,hneg,_⟩ := adverse_iff.mp hn
  exact hneg (h n h₁ h₂ p ho hc)

end PentMix.Table.Vary
