import RegularMix

open MeasureTheory
namespace RegularMix

def Pentagon3Spec : Prop :=
  ∀ θ : ℝ, AreaOK (polygon 5 0 1 θ) ∧ Joint (polygon 5 0 1 θ) 3 0


end RegularMix
