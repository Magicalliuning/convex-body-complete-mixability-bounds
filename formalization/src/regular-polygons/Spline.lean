import Simplex
import Golden

/-! Exact evaluation of all projected column integrals.
Here F and G are the first and second primitives based at zero. -/
noncomputable section
open Set MeasureTheory
namespace RegularMix.P5

private lemma av_eval {f : ℝ → ℝ} (hf : Continuous f) {p q s : ℝ}
    (he : (q-p)*s = 1) :
    av (prim f) p q = s * (prim (prim f) q - prim (prim f) p) := by
  rw [← av_prim (prim_cont hf)]
  linear_combination -av (prim f) p q * he

private lemma tri_eval {f : ℝ → ℝ} (hf : Continuous f) {p q r u v w : ℝ}
    (hu : (q-p)*u = 1) (hv : (r-p)*v = 1) (hw : (r-q)*w = 1) :
    tri f p q r =
      u * (w * (prim (prim f) r - prim (prim f) q) -
        v * (prim (prim f) r - prim (prim f) p)) := by
  unfold tri
  rw [av_eval hf hw, av_eval hf hv]
  have hd : q-p ≠ 0 := left_ne_zero_of_mul_eq_one hu
  apply (div_eq_iff hd).mpr
  linear_combination -(w * (prim (prim f) r - prim (prim f) q) -
    v * (prim (prim f) r - prim (prim f) p)) * hu

private lemma zero_pair {f : ℝ → ℝ} (hf : Continuous f) {p s : ℝ}
    (he : p*s = 1) : tri f p 0 0 = s^2 * prim (prim f) p := by
  have hd : p ≠ 0 := left_ne_zero_of_mul_eq_one he
  have he' : (0-p)*(-s) = 1 := by linear_combination he
  unfold tri
  rw [av_diag, prim_zero, av_eval hf he', prim_zero]
  apply (div_eq_iff (by simpa using hd : (0:ℝ)-p ≠ 0)).mpr
  linear_combination (s * prim (prim f) p) * he

private lemma d_t : (t-0)*(1+t) = 1 := by linear_combination golden
private lemma d_c : (c-0)*(2-t) = 1 := by unfold c; linear_combination -golden / 5
private lemma d_a : a*(4+3*t) = 1 := by unfold a; linear_combination 9*golden/5
private lemma d_ta : (t-a)*(1+2*t) = 1 := by unfold a; linear_combination 4*golden/5
private lemma d_ca : (c-a)*((3+t)/2) = 1 := by unfold a c; linear_combination -golden/5
private lemma d_ct : (c-t)*(7+4*t) = 1 := by unfold c; linear_combination -16*golden/5
private lemma d_1t : (1-t)*(2+t) = 1 := by linear_combination -golden
private lemma d_1c : (1-c)*(3+t) = 1 := by unfold c; linear_combination -golden/5

private lemma rev {p q u : ℝ} (h : (q-p)*u = 1) : (p-q)*(-u) = 1 := by
  linear_combination h

private lemma atc {f : ℝ → ℝ} (hf : Continuous f) :
    tri f a t c =
      (5+5*t)/2 * prim (prim f) a - (15+10*t) * prim (prim f) t +
      (25+15*t)/2 * prim (prim f) c := by
  rw [tri_eval hf d_ta d_ca d_ct]
  linear_combination (prim (prim f) a - 8*prim (prim f) t + 7*prim (prim f) c) * golden

private lemma act {f : ℝ → ℝ} (hf : Continuous f) :
    tri f a c t = tri f a t c := by
  rw [tri_eval hf d_ca d_ta (rev d_ct), atc hf]
  linear_combination (prim (prim f) a - 3*prim (prim f) t + 2*prim (prim f) c) * golden

private lemma oct {f : ℝ → ℝ} (hf : Continuous f) :
    tri f 1 c t =
      (7+4*t) * prim (prim f) 1 - (25+15*t) * prim (prim f) c +
      (18+11*t) * prim (prim f) t := by
  rw [tri_eval hf (rev d_1c) (rev d_1t) (rev d_ct)]
  linear_combination (prim (prim f) 1 - 4*prim (prim f) c + 3*prim (prim f) t) * golden

private lemma otc {f : ℝ → ℝ} (hf : Continuous f) :
    tri f 1 t c = tri f 1 c t := by
  rw [tri_eval hf (rev d_1t) (rev d_1c) d_ct, oct hf]
  linear_combination (prim (prim f) 1 - 5*prim (prim f) c + 4*prim (prim f) t) * golden

private lemma azt {f : ℝ → ℝ} (hf : Continuous f) :
    tri f a 0 t =
      (3+t)*prim (prim f) t - (10+5*t)*prim (prim f) a := by
  have h : (0-a)*(-(4+3*t)) = 1 := by linear_combination d_a
  rw [tri_eval hf h d_ta d_t, prim_zero]
  linear_combination (3*prim (prim f) t - 6*prim (prim f) a) * golden

private lemma acz {f : ℝ → ℝ} (hf : Continuous f) :
    tri f a c 0 =
      5/2 * prim (prim f) c - (15+10*t)/2 * prim (prim f) a := by
  have h : (0-a)*(-(4+3*t)) = 1 := by linear_combination d_a
  rw [tri_eval hf d_ca h (rev d_c), prim_zero]
  linear_combination ((-prim (prim f) c - 3*prim (prim f) a)/2) * golden

def first (f : ℝ → ℝ) : ℝ := tri f 1 0 0 + tri f a t c + tri f a c t
def second (f : ℝ → ℝ) : ℝ := tri f a 0 0 + tri f a t c + tri f 1 c t
def third (f : ℝ → ℝ) : ℝ := tri f a 0 t + tri f a c 0 + tri f 1 t c

private lemma azz {f : ℝ → ℝ} (hf : Continuous f) :
    tri f a 0 0 = (25+15*t)*prim (prim f) a := by
  rw [zero_pair hf d_a]
  linear_combination 9 * prim (prim f) a * golden

theorem spline_identity {f : ℝ → ℝ} (hf : Continuous f) :
    m * first f + (3/5-m) * second f + 2/5 * third f =
      3*c*((2+t)*prim (prim f) 1 - (2+2*t)*prim (prim f) t) := by
  unfold first second third
  rw [zero_pair hf (show (1:ℝ)*1 = 1 by norm_num), azz hf, act hf, otc hf,
    azt hf, acz hf, atc hf, oct hf]
  have alg (A T C O : ℝ) :
      m * (1^2 * O + ((5+5*t)/2*A - (15+10*t)*T + (25+15*t)/2*C)
        + ((5+5*t)/2*A - (15+10*t)*T + (25+15*t)/2*C)) +
      (3/5-m)*((25+15*t)*A + ((5+5*t)/2*A - (15+10*t)*T + (25+15*t)/2*C)
        + ((7+4*t)*O - (25+15*t)*C + (18+11*t)*T)) +
      2/5 * (((3+t)*T - (10+5*t)*A) + (5/2*C - (15+10*t)/2*A)
        + ((7+4*t)*O - (25+15*t)*C + (18+11*t)*T)) =
      3*c*((2+t)*O - (2+2*t)*T) := by
    unfold m c
    linear_combination (-5*A - 36/5*T + 9*C - 11/5*O) * golden
  exact alg _ _ _ _

end RegularMix.P5
