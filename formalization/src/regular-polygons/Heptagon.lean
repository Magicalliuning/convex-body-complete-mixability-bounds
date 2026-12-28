import SevenChart
import SevenSupport
import SevenWeights

/-! Six exact triangles for the remaining three-copy heptagon.
No external theorem on regular polygons is assumed. -/
noncomputable section
open Set MeasureTheory
namespace RegularMix.Seven
open P5 (prim prim_zero)

theorem width_integral {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0:ℝ)..d, width x * f x) =
      (v-u)*G f b + (-r-v)*G f c + r*G f d := by
  have hi : Continuous (fun x => width x * f x) := width_cont.mul hf
  have h1 : (∫ x in (0:ℝ)..b, width x * f x) = ∫ x in (0:ℝ)..b, (u*x+1)*f x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le b0.le]
    intro x hx
    exact congrArg (· * f x) (width_low hx.2)
  have h2 : (∫ x in b..c, width x * f x) = ∫ x in b..c, (v*x+(2*t-1))*f x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le bc.le]
    intro x hx
    exact congrArg (· * f x) (width_mid hx.1 hx.2)
  have h3 : (∫ x in c..d, width x * f x) = ∫ x in c..d, ((-r)*x+q)*f x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le cd.le]
    intro x hx
    exact congrArg (· * f x) (width_tip hx.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable 0 c)
      (hi.intervalIntegrable c d),
    ← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable 0 b)
      (hi.intervalIntegrable b c), h1, h2, h3, Slice.affine_int hf, Slice.affine_int hf,
    Slice.affine_int hf, prim_zero, prim_zero, show u*b+1 = H from low_b,
    show v*b+(2*t-1)=H from mid_b, show v*c+(2*t-1)=t from mid_c,
    show (-r)*c+q=t from tip_c, show (-r)*d+q=0 from tip_d]
  unfold G
  ring

theorem test_horizontal {f : ℝ → ℝ} (hf : Continuous f)
    (ht : ∀ x y z, Good x y z → 0 ≤ f x + f y + f z) :
    0 ≤ ∫ x in (0:ℝ)..d, width x * f x := by
  have ae := (a1.trans b1).trans be
  have aj := ae.trans ej
  have ac := aj.trans jc
  have jd := jc.trans cd
  have h1 : 0 ≤ block1 f := table hf ht row_tip row_base row_one d0.ne' aj.ne aj.ne
  have h2 : 0 ≤ block2 f := table hf ht row_tip row_aux row_half (ej.trans jd).ne' ac.ne a0.ne'
  have h3 : 0 ≤ block3 f := table hf ht row_tip row_half row_middle jd.ne' aj.ne a0.ne'
  have h4 : 0 ≤ block4 f := table hf ht row_tip row_left row_left.swap d0.ne' ae.ne ac.ne
  have h5 : 0 ≤ block5 f := table hf ht row_tip row_half row_middle.swap jd.ne' aj.ne a0.ne'
  have h6 : 0 ≤ block6 f := table hf ht row_tip row_half row_knot jd.ne' aj.ne a0.ne'
  have hw := add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (mul_nonneg W1_pos.le h1) (mul_nonneg W2_pos.le h2))
    (mul_nonneg W3_pos.le h3)) (mul_nonneg W4_pos.le h4)) (mul_nonneg W5_pos.le h5))
    (mul_nonneg W6_pos.le h6)
  rw [aggregate hf, ← width_integral hf] at hw
  exact nonneg_of_mul_nonneg_right hw (by norm_num : (0:ℝ) < 63)

end RegularMix.Seven

namespace RegularMix
open Seven

theorem heptagon3 (θ : ℝ) : Joint (polygon 7 0 1 θ) 3 0 := by
  refine Slice.of_test (by decide) θ Lpos Vpos Lt width_cont width_nonneg positive_slice
    (chart_mem θ) ?_
  intro F hF ht
  apply test_horizontal (Slice.vertical_cont width_cont hF)
  intro x y z h
  exact spatial hF ht h

end RegularMix
end
