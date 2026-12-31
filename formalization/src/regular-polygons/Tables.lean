import Slice
import Simplex

/-! Common barycentric variables for any number of columns. Both the
distinct-knot formula and the double zero are exact integral identities.
The primitive evaluations generalize those of the companion Spline module. -/
noncomputable section
open MeasureTheory Set
namespace RegularMix.Slice
open P5 (seg av av_diag av_prim prim prim_zero prim_cont tri col)

def sample (p q r : ℝ) (v : ℝ × ℝ) : ℝ := col p q r v.1 v.2

lemma sample_cont (p q r : ℝ) : Continuous (sample p q r) := by
  unfold sample col seg
  fun_prop

lemma sample_mem {p q r D : ℝ} (hp : p ∈ Icc (0:ℝ) D)
    (hq : q ∈ Icc (0:ℝ) D) (hr : r ∈ Icc (0:ℝ) D)
    {s u : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    sample p q r (s,u) ∈ Icc (0:ℝ) D :=
  P5.seg_in (P5.seg_in hp hr hs) (P5.seg_in hq hr hs) hu

def outer (g : ℝ × ℝ → ℝ) (s : ℝ) : ℝ :=
  (1-s) * ∫ u in (0:ℝ)..1, g (s,u)

lemma outer_cont {g : ℝ × ℝ → ℝ} (hg : Continuous g) : Continuous (outer g) := by
  unfold outer
  apply Continuous.mul (by fun_prop)
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hg

def mean2 (g : ℝ × ℝ → ℝ) := ∫ s in (0:ℝ)..1, outer g s

lemma mean2_add {g h : ℝ × ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) :
    mean2 (fun v => g v + h v) = mean2 g + mean2 h := by
  have he : outer (fun v => g v + h v) = fun s => outer g s + outer h s := by
    funext s
    have h1 : Continuous (fun u => g (s,u)) := by fun_prop
    have h2 : Continuous (fun u => h (s,u)) := by fun_prop
    unfold outer
    rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
      mul_add]
  unfold mean2
  rw [he, intervalIntegral.integral_add ((outer_cont hg).intervalIntegrable _ _)
    ((outer_cont hh).intervalIntegrable _ _)]

lemma mean2_nonneg {g : ℝ × ℝ → ℝ} (hg : ∀ s ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
    0 ≤ g (s,u)) : 0 ≤ mean2 g := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro s hs
  exact mul_nonneg (sub_nonneg.mpr hs.2) (intervalIntegral.integral_nonneg zero_le_one (hg s hs))

lemma mean2_tri {f : ℝ → ℝ} (hf : Continuous f) {p q r : ℝ} (hpq : p ≠ q) :
    mean2 (fun v => f (sample p q r v)) = tri f p q r := by
  have h (x : ℝ) : Continuous (fun s => prim f (seg x r s)) :=
    (prim_cont hf).comp (by unfold seg; fun_prop : Continuous (seg x r))
  have he : outer (fun v => f (sample p q r v)) =
      fun s => (prim f (seg q r s) - prim f (seg p r s)) / (q-p) := by
    funext s
    change (1-s) * av f (seg p r s) (seg q r s) = _
    apply (eq_div_iff (sub_ne_zero.mpr hpq.symm)).mpr
    rw [← av_prim hf]
    unfold seg
    ring
  unfold mean2 tri av
  rw [he, intervalIntegral.integral_div, intervalIntegral.integral_sub
    ((h q).intervalIntegrable _ _) ((h p).intervalIntegrable _ _)]

lemma affine_one {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0:ℝ)..1, (1-x)*f x) = prim (prim f) 1 := by
  have e : ∀ x : ℝ, 1-x = (-1)*x + 1 := by intro x; ring
  simp_rw [e]
  rw [affine_int hf, prim_zero, prim_zero]
  ring

lemma mean2_diag {f : ℝ → ℝ} (hf : Continuous f) :
    mean2 (fun v => f (sample 0 0 1 v)) = prim (prim f) 1 := by
  have he : outer (fun v => f (sample 0 0 1 v)) = fun s => (1-s) * f s := by
    funext s
    change (1-s) * av f (seg 0 1 s) (seg 0 1 s) = _
    rw [av_diag]
    simp [seg]
  rw [mean2, he, affine_one hf]

lemma av_eval {f : ℝ → ℝ} (hf : Continuous f) {p q s : ℝ}
    (he : (q-p)*s = 1) :
    av (prim f) p q = s * (prim (prim f) q - prim (prim f) p) := by
  rw [← av_prim (prim_cont hf)]
  linear_combination -av (prim f) p q * he

lemma tri_eval {f : ℝ → ℝ} (hf : Continuous f) {p q r u v w : ℝ}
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

lemma zero_pair {f : ℝ → ℝ} (hf : Continuous f) {p s : ℝ}
    (he : p*s = 1) : tri f p 0 0 = s^2 * prim (prim f) p := by
  have hd : p ≠ 0 := left_ne_zero_of_mul_eq_one he
  have he' : (0-p)*(-s) = 1 := by linear_combination he
  unfold tri
  rw [av_diag, prim_zero, av_eval hf he', prim_zero]
  apply (div_eq_iff (by simpa using hd : (0:ℝ)-p ≠ 0)).mpr
  linear_combination (s * prim (prim f) p) * he


lemma tri_swap (f : ℝ → ℝ) (x y z : ℝ) : tri f x y z = tri f y x z := by
  unfold tri
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

end RegularMix.Slice
end
