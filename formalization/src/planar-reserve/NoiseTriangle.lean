import SmoothArea

/- The checked common random direction theorem supplies the needed
   length ratio without a radial interpolation table. The three vectors
   are not required to be collinear. -/
noncomputable section
open Set MeasureTheory FinanceSym3 OddCritical FinanceDirections Pointwise
namespace PlanarReserve

variable {C S : Set E} {f : Obs}

theorem three_directions (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (u v w : Direction) (A B D : Obs) (h : ∀ x : Three 2, proj u x ∈ C → proj v x ∈ C →
      proj w x ∈ C → 0 ≤ A (proj u x) + B (proj v x) + D (proj w x)) :
    0 ≤ (∫ x, A x ∂uniformOn C) + (∫ x, B x ∂uniformOn C) + ∫ x, D x ∂uniformOn C := by
  obtain ⟨μ,hμ,hm⟩ := all_directions hC hs
  have hin (a : Direction) : ∀ᵐ x ∂μ, proj a x ∈ C := by
    have ha : ∀ᵐ y ∂μ.map (proj a), y ∈ C := by rw [hm]; exact uniform_mem hC
    exact ae_of_ae_map (proj_cont a).measurable.aemeasurable ha
  have hi (a : Direction) (g : Obs) : Integrable (fun x => g (proj a x)) μ :=
    (g.compContinuous ⟨_,proj_cont a⟩).integrable μ
  have he (a : Direction) (g : Obs) :
      (∫ x, g x ∂uniformOn C) = ∫ x, g (proj a x) ∂μ := by
    rw [← hm a,integral_map (proj_cont a).measurable.aemeasurable
      g.continuous.aestronglyMeasurable]
  have hj : Integrable (fun x => A (proj u x) + B (proj v x)) μ := (hi u A).add (hi v B)
  rw [he u A,he v B,he w D,← integral_add (hi u A) (hi v B),← integral_add hj (hi w D)]
  apply integral_nonneg_of_ae
  filter_upwards [hin u,hin v,hin w] with x hu hv hw
  exact h x hu hv hw

def down (f : Obs) : Obs :=
  f.compContinuous (⟨fun x => (-1/2:ℝ) • x,by fun_prop⟩ : C(E,E))

theorem down_eq (f : Obs) (x : E) : down f x = f ((-1/2:ℝ) • x) := rfl

theorem down_inside (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    {x : E} (hx : x ∈ C) : (-1/2:ℝ) • x ∈ C :=
  signed_mem hC.2.1 (core_zero hC hs) hs hx ⟨by norm_num,by norm_num⟩

theorem noise_triangle (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hsub : C ⊆ S) (hf : BalancedTest 3 S f) (s : ℝ) (x y z : E)
    (hx : ∀ u ∈ C, (-1/2:ℝ) • x + s • u ∈ C)
    (hy : ∀ u ∈ C, y+(5*s/4) • u ∈ C)
    (hz : ∀ u ∈ C, z+(5*s/4) • u ∈ C)
    (he : z = (-1/4:ℝ) • x - y) :
    0 ≤ avg C s (down f) ((-1/2:ℝ) • x) + avg C (5*s/4) f y + avg C (5*s/4) f z := by
  let b := Real.sqrt (24/25)
  have hb : b^2 = 24/25 := Real.sq_sqrt (by norm_num)
  let v : Direction := ⟨1/5,b,0,by rw [hb]; norm_num⟩
  let w : Direction := ⟨1/5,-b,0,by rw [neg_sq,hb]; norm_num⟩
  apply three_directions hC hs axisX v w (atRow s (down f) ((-1/2:ℝ) • x))
    (atRow (5*s/4) f y) (atRow (5*s/4) f z)
  intro p hu hv hw
  refine test_three hf (hsub (down_inside hC hs (hx _ hu))) (hsub (hy _ hv)) (hsub (hz _ hw)) ?_
  change (-1/2:ℝ) • ((-1/2:ℝ) • x + s • proj axisX p) +
    (y + (5*s/4) • proj v p) + (z + (5*s/4) • proj w p) = 0
  rw [he]
  simp only [proj,axisX,v,w]
  module

end PlanarReserve
