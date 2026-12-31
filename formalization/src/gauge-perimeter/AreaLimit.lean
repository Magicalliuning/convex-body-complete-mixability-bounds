import PolyApprox
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/- Quantitative squeeze. Equality points of the limiting body stay in
   every approximating body. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace GaugePlane

def ratio (n : ℕ) : ℝ := 1 - (1 / ((n:ℝ)+1)) / 2

theorem ratio_bounds (n : ℕ) : 1/2 ≤ ratio n ∧ ratio n < 1 := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hl : 1 / ((n:ℝ)+1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hu : 0 < 1 / ((n:ℝ)+1) := by positivity
  unfold ratio
  constructor <;> linarith

theorem ratio_tendsto : Tendsto ratio atTop (𝓝 1) := by
  have he := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2)
  unfold ratio
  simpa using he

variable {p : V → ℝ} {q : ℕ → V → ℝ}

structure Approx (p : V → ℝ) (q : ℕ → V → ℝ) : Prop where
  base : Shape p
  polys : ∀ n, Nonempty (Polygon (q n))
  squeeze : ∀ n x, ratio n * p x ≤ q n x ∧ q n x ≤ p x

theorem Shape.sequence (hp : Shape p) : ∃ q, Approx p q := by
  have he (n : ℕ) := hp.approximate
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (ratio_bounds n).1) (ratio_bounds n).2
  choose q hq using he
  exact ⟨q,hp,fun n => (hq n).1,fun n => (hq n).2⟩

namespace Approx

theorem geom (h : Approx p q) (n : ℕ) : Shape (q n) := (h.polys n).some.geom

theorem upper (h : Approx p q) (n : ℕ) (x : V) : p x ≤ 2 * q n x := by
  have hm := mul_le_mul_of_nonneg_right (ratio_bounds n).1 (h.base.nn x)
  linarith only [hm,(h.squeeze n x).1]

theorem common (h : Approx p q) (n : ℕ) : body (q n) ⊆ {x | p x ≤ 4} := by
  intro x hx
  change q n x + q n (-x) ≤ 2 at hx
  change p x ≤ 4
  linarith only [h.upper n x,(h.geom n).nn (-x),hx]

theorem outer (h : Approx p q) (n : ℕ) : body p ⊆ body (q n) :=
  fun x hx => (add_le_add (h.squeeze n x).2 (h.squeeze n (-x)).2).trans hx

theorem gauge_limit (h : Approx p q) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {v : ℕ → V} {x : V} (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n => q (φ n) (v n)) atTop (𝓝 (p x)) := by
  have he := (h.base.cont.tendsto x).comp hv
  have hi := (ratio_tendsto.comp hφ).mul he
  rw [one_mul] at hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hi he
    (fun n => (h.squeeze (φ n) (v n)).1) (fun n => (h.squeeze (φ n) (v n)).2)

theorem indicator (h : Approx p q) (f : V → ℝ) (x : V) :
    Tendsto (fun n => (body (q n)).indicator f x) atTop (𝓝 ((body p).indicator f x)) := by
  by_cases hx : x ∈ body p
  · rw [indicator_of_mem hx]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      (indicator_of_mem (h.outer n hx) f).symm)
  rw [indicator_of_notMem hx]
  have hi : 2 < p x + p (-x) := lt_of_not_ge hx
  have hl (y : V) : Tendsto (fun n => q n y) atTop (𝓝 (p y)) :=
    h.gauge_limit tendsto_id (tendsto_const_nhds (x := y))
  apply tendsto_const_nhds.congr'
  filter_upwards [((hl x).add (hl (-x))).eventually_const_lt hi] with n hn
  exact (indicator_of_notMem (show x ∉ body (q n) from hn.not_ge) f).symm

theorem area_integral (h : Approx p q) (f : V → ℝ) (hf : Continuous f) :
    Tendsto (fun n => ∫ x in body (q n), f x) atTop (𝓝 (∫ x in body p, f x)) := by
  let B := {x | p x ≤ 4}
  have hb : IsCompact B := h.base.sublevel 4
  have hi : Integrable (B.indicator (fun x => ‖f x‖)) (volume : Measure V) :=
    (hf.norm.continuousOn.integrableOn_compact hb).integrable_indicator hb.measurableSet
  have hm (n : ℕ) : AEStronglyMeasurable ((body (q n)).indicator f) (volume : Measure V) :=
    (hf.measurable.indicator (h.geom n).body_closed.measurableSet).aestronglyMeasurable
  have hd (n : ℕ) : ∀ᵐ x ∂(volume : Measure V),
      ‖(body (q n)).indicator f x‖ ≤ B.indicator (fun x => ‖f x‖) x := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ body (q n)
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ B from h.common n hx)]
    rw [indicator_of_notMem hx,norm_zero]
    exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) x
  have ht := tendsto_integral_of_dominated_convergence
    (F := fun n => (body (q n)).indicator f) (f := (body p).indicator f)
    _ hm hi hd (Eventually.of_forall (h.indicator f))
  have he (n : ℕ) := integral_indicator (μ := (volume : Measure V)) (f := f)
    (h.geom n).body_closed.measurableSet
  simp_rw [he,integral_indicator h.base.body_closed.measurableSet] at ht
  exact ht

theorem normalized (h : Approx p q) (f : V → ℝ) (hf : Continuous f) :
    Tendsto (fun n => ∫ x, f x ∂uniformOn (body (q n))) atTop
      (𝓝 (∫ x, f x ∂uniformOn (body p))) := by
  have ha := h.area_integral (fun _ => 1) continuous_const
  simp only [setIntegral_const,smul_eq_mul,mul_one,measureReal_def] at ha
  have hn : (volume (body p)).toReal ≠ 0 :=
    (ENNReal.toReal_pos_iff.mpr ⟨h.base.area_pos, h.base.body_compact.measure_lt_top⟩).ne'
  simp only [uniformOn,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  exact (ha.inv₀ hn).mul (h.area_integral f hf)

end Approx
end GaugePlane
