import RegularMix
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! D-MIX-REG-REST-01-v1-proof-v1. Statements only, no unproved declarations. -/
open MeasureTheory
namespace RegularMix

def UnitClaim (k n : ℕ) : Prop :=
  ∀ θ : ℝ, AreaOK (polygon k 0 1 θ) ∧ Joint (polygon k 0 1 θ) n 0

def Pentagon4Spec : Prop := UnitClaim 5 4
def Heptagon4Spec : Prop := UnitClaim 7 4
def Heptagon5Spec : Prop := UnitClaim 7 5
def Heptagon8Spec : Prop := UnitClaim 7 8

def RegularAllSpec : Prop :=
  ∀ k n : ℕ, 3 ≤ k → 3 ≤ n → ∀ c : E, ∀ r θ : ℝ, 0 < r →
    AreaOK (polygon k c r θ) ∧
    Integrable (fun x : E => x) (uniformOn (polygon k c r θ)) ∧
    (∫ x : E, x ∂uniformOn (polygon k c r θ)) = c ∧
    Joint (polygon k c r θ) n ((n : ℝ) • c)


end RegularMix
