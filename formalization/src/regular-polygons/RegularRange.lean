import EvenShape
import Pentagon3
import Similarity

/-! Closure from three consecutive sizes, and the full range covered
without the two remaining slice arguments. The pentagon theorem is an
import from the separately authored, locked companion package. -/
noncomputable section
open MeasureTheory
namespace RegularMix.Rest

lemma from_window {n : ℕ} {P : Set E} (hn : 3 ≤ n)
    (h3 : Joint P 3 0) (h4 : Joint P 4 0) (h5 : Joint P 5 0) : Joint P n 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hu : n ≤ 5
    · rcases (show n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl|rfl|rfl
      · exact h3
      · exact h4
      · exact h5
    · have hprev := ih (n-3) (by omega) (by omega)
      simpa only [Nat.sub_add_cancel (by omega : 3 ≤ n)] using hprev.add_zero h3

lemma odd_three_range {k : ℕ} (hk : 5 ≤ k) (ho : k%2 = 1) (hx : k ≠ 7) (θ : ℝ) :
    Joint (polygon k 0 1 θ) 3 0 := by
  by_cases h5 : k = 5
  · subst k; exact pentagon3 θ
  by_cases hu : k = 11 ∨ k = 17 ∨ k = 23
  · exact reversed_three hu θ
  exact three_large (by omega) (by omega) θ

lemma odd_five_range {k : ℕ} (hk : 5 ≤ k) (ho : k%2 = 1) (θ : ℝ) :
    Joint (polygon k 0 1 θ) 5 0 := by
  by_cases hu : 13 ≤ k ∧ k ≠ 17
  · exact five_large hu.1 hu.2 θ
  rcases (show k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 17 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact five_five θ
  · exact heptagon5 θ
  · exact five_nine θ
  · exact five_small (by decide) (by decide) 3 (by decide) θ
  · exact five_seventeen θ

lemma unit_range {k n : ℕ} (hk : 4 ≤ k) (hx : k ≠ 7) (hn : 3 ≤ n) (θ : ℝ) :
    Joint (polygon k 0 1 θ) n 0 := by
  by_cases he : k%2 = 0
  · exact even_all (by omega) he hn θ
  have ho : k%2 = 1 := by omega
  have h5 : 5 ≤ k := by omega
  have h4 : Joint (polygon k 0 1 θ) 4 0 := by
    by_cases hp : k = 5
    · subst k; exact pentagon4 θ
    exact four_ge_five h5 θ
  exact from_window hn (odd_three_range h5 ho hx θ) h4 (odd_five_range h5 ho θ)

theorem regular_range {k n : ℕ} (hk : 4 ≤ k) (hx : k ≠ 7) (hn : 3 ≤ n) (c : E)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    AreaOK (polygon k c r θ) ∧
    Integrable (fun x : E => x) (uniformOn (polygon k c r θ)) ∧
    (∫ x : E, x ∂uniformOn (polygon k c r θ)) = c ∧
    Joint (polygon k c r θ) n ((n:ℝ) • c) :=
  all_from_unit (by omega) hn c hr θ (unit_range hk hx hn θ)

end RegularMix.Rest
end
