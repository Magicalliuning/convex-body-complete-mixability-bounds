import SevenColumns
import SevenWidth

/-! Integer-polynomial weights for the six tables. The combination
cancels the auxiliary knots a,1,e,j in the integral of every test. -/
noncomputable section
namespace RegularMix.Seven
open P5 (prim prim_zero tri)

def W1 : ℝ := -66 + 4*t + 43*t^2
lemma W1_pos : 0 < W1 := by
  unfold W1; linarith only [tl, tu, tsq_l, tsq_u]

def W2 : ℝ := -42 + 84*t - 21*t^2
lemma W2_pos : 0 < W2 := by
  unfold W2; linarith only [tl, tu, tsq_l, tsq_u]

def W3 : ℝ := 61 + 68*t - 46*t^2
lemma W3_pos : 0 < W3 := by
  unfold W3; linarith only [tl, tu, tsq_l, tsq_u]

def W4 : ℝ := 105 + 42*t - 42*t^2
lemma W4_pos : 0 < W4 := by
  unfold W4; linarith only [tl, tu, tsq_l, tsq_u]

def W5 : ℝ := -54 + 30*t + 18*t^2
lemma W5_pos : 0 < W5 := by
  unfold W5; linarith only [tl, tu, tsq_l, tsq_u]

def W6 : ℝ := -4 - 81*t + 48*t^2
lemma W6_pos : 0 < W6 := by
  unfold W6; linarith only [tl, tu, tsq_l, tsq_u]

lemma total_weight : W1 + W2 + W3 + W4 + W5 + W6 = 147*t := by
  unfold W1 W2 W3 W4 W5 W6; ring

private lemma coeff_a :
    W1*((-4 - 4*t + 6*t^2)/7) +
    W2*((19 - 9*t + 3*t^2)/7) +
    W3*((12 + 5*t - 18*t^2)/7) +
    W4*(2 - 8*t + 4*t^2) +
    W5*((9 + 2*t - 3*t^2)/7) +
    W6*((12 - 23*t - 4*t^2)/7) = 0 := by
  unfold W1 W2 W3 W4 W5 W6
  linear_combination (162 - 57*t) * cubic

private lemma coeff_g :
    W1*(-2*t + t^2) +
    W3*(t + t^2) +
    W5*((30 - 2*t - 20*t^2)/13) +
    W6*(t + t^2) = 0 := by
  unfold W1 W3 W5 W6
  linear_combination ((-1620 + 225*t)/13) * cubic

private lemma coeff_b :
    W1*((10 - 8*t - 4*t^2)/13) +
    W3*((10 - 8*t - 4*t^2)/13) +
    W5*((1 + t + 2*t^2)/7) +
    W6*((-116 - 32*t + 62*t^2)/91) = 36 + 36*t - 54*t^2 := by
  unfold W1 W3 W5 W6
  linear_combination ((-552 + 504*t)/13) * cubic

private lemma coeff_e :
    W2*(2) +
    W4*(-4 + 12*t - 6*t^2) = 0 := by
  unfold W2 W4
  linear_combination (-504 + 252*t) * cubic

private lemma coeff_j :
    W1*((-200 + 472*t - 232*t^2)/91) +
    W2*((-408 + 1944*t - 1320*t^2)/287) +
    W3*((-2896 - 5920*t + 7648*t^2)/3731) +
    W5*((-10768 - 2312*t + 7976*t^2)/3731) +
    W6*((-4240 + 23984*t - 14528*t^2)/3731) = 0 := by
  unfold W1 W2 W3 W5 W6
  linear_combination ((169392 - 136320*t)/533) * cubic

private lemma coeff_c :
    W1*(2 - 4*t + 2*t^2) +
    W2*(2 - 4*t + 2*t^2) +
    W3*((2 + 2*t - 10*t^2)/7) +
    W4*(2 - 4*t + 2*t^2) +
    W5*((2 + 2*t - 10*t^2)/7) +
    W6*(2 - 4*t + 2*t^2) = 54 - 72*t - 18*t^2 := by
  unfold W1 W2 W3 W4 W5 W6
  linear_combination (-66 + 96*t) * cubic

private lemma coeff_d :
    W1*((-4 + 17*t - 8*t^2)/7) +
    W2*((-94 - 20*t + 48*t^2)/41) +
    W3*((2 + 58*t + 74*t^2)/287) +
    W4*((3 - 5*t + 2*t^2)/7) +
    W5*((2 + 58*t + 74*t^2)/287) +
    W6*((200 + 60*t - 62*t^2)/287) = -18 + 45*t + 27*t^2 := by
  unfold W1 W2 W3 W4 W5 W6
  linear_combination ((7965 - 4236*t)/41) * cubic

theorem aggregate {f : ℝ → ℝ} (hf : Continuous f) :
    W1*block1 f + W2*block2 f + W3*block3 f +
    W4*block4 f + W5*block5 f + W6*block6 f =
    63*((v-u)*G f b + (-r-v)*G f c + r*G f d) := by
  rw [block1_eval hf, block2_eval hf, block3_eval hf, block4_eval hf, block5_eval hf, block6_eval hf]
  unfold u v r
  linear_combination (G f a) * coeff_a +
    (G f 1) * coeff_g +
    (G f b) * coeff_b +
    (G f e) * coeff_e +
    (G f j) * coeff_j +
    (G f c) * coeff_c +
    (G f d) * coeff_d

end RegularMix.Seven
end
