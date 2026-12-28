import Averages

/-! A common pair of barycentric parameters for three scalar outputs.
We integrate the affine triangular projection exactly by two primitives. -/
noncomputable section
open MeasureTheory Set
namespace RegularMix.P5

/-- The weights are (1−s)(1−u), (1−s)u, s. -/
def col (p q r s u : ℝ) : ℝ := seg (seg p r s) (seg q r s) u

/-- Unnormalised triangle integral. The formula also works when q = r. -/
def tri (f : ℝ → ℝ) (p q r : ℝ) : ℝ :=
  (av (prim f) q r - av (prim f) p r) / (q-p)

private def chord (f : ℝ → ℝ) (p q r s : ℝ) : ℝ :=
  (prim f (seg q r s) - prim f (seg p r s)) / (q-p)

private lemma chord_eq {f : ℝ → ℝ} (hf : Continuous f) {p q : ℝ} (hpq : p ≠ q)
    (r s : ℝ) : chord f p q r s = (1-s) * av f (seg p r s) (seg q r s) := by
  unfold chord
  apply (div_eq_iff (sub_ne_zero.mpr hpq.symm)).mpr
  rw [← av_prim hf]
  unfold seg
  ring

private lemma chord_cont {f : ℝ → ℝ} (hf : Continuous f) (p q r : ℝ) :
    Continuous (chord f p q r) := by
  unfold chord seg
  have h := prim_cont hf
  fun_prop

private lemma chord_int {f : ℝ → ℝ} (hf : Continuous f) (p q r : ℝ) :
    (∫ s in (0 : ℝ)..1, chord f p q r s) = tri f p q r := by
  have h (x : ℝ) : Continuous (fun s => prim f (seg x r s)) :=
    (prim_cont hf).comp (by unfold seg; fun_prop : Continuous (seg x r))
  unfold chord tri av
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    ((h q).intervalIntegrable _ _) ((h p).intervalIntegrable _ _)]

theorem triangle_test {f : ℝ → ℝ} (hf : Continuous f)
    {p q r p' q' r' p'' q'' r'' : ℝ} (d : p ≠ q) (d' : p' ≠ q') (d'' : p'' ≠ q'')
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      0 ≤ f (col p q r s u) + f (col p' q' r' s u) + f (col p'' q'' r'' s u)) :
    0 ≤ tri f p q r + tri f p' q' r' + tri f p'' q'' r'' := by
  rw [← chord_int hf, ← chord_int hf, ← chord_int hf]
  apply int3 (chord_cont hf _ _ _) (chord_cont hf _ _ _) (chord_cont hf _ _ _)
  intro s hs
  rw [chord_eq hf d, chord_eq hf d', chord_eq hf d'', ← mul_add, ← mul_add]
  exact mul_nonneg (sub_nonneg.mpr hs.2) (av3 hf hf hf (hp s hs))

end RegularMix.P5
