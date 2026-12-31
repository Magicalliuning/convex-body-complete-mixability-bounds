import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/- The standard product measure on V is planar Lebesgue measure. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace GaugePlane

abbrev V := ℝ × ℝ
abbrev Form := V →ₗ[ℝ] ℝ
abbrev State := V × ℝ
abbrev Triple := Fin 3 → V

def body (p : V → ℝ) : Set V := {x | p x + p (-x) ≤ 2}
def uniformOn (K : Set V) : Measure V := (volume K)⁻¹ • volume.restrict K

structure Shape (p : V → ℝ) : Prop where
  cont : Continuous p
  nn : ∀ x, 0 ≤ p x
  add : ∀ x y, p (x+y) ≤ p x + p y
  hom : ∀ {r : ℝ}, 0 ≤ r → ∀ x, p (r • x) = r * p x
  bound : ∃ R : ℝ, 0 < R ∧ ∀ x, ‖x‖ ≤ R * p x

theorem shape_gauge {D : Set V} (hc : IsCompact D) (hv : Convex ℝ D)
    (ho : (0 : V) ∈ interior D) : Shape (gauge D) := by
  have hn := mem_interior_iff_mem_nhds.mp ho
  have ha := absorbent_nhds_zero (𝕜 := ℝ) hn
  refine ⟨continuous_gauge hv hn, gauge_nonneg, gauge_add_le hv ha,
    fun h x => gauge_smul_of_nonneg h x, ?_⟩
  obtain ⟨r,hr⟩ := hc.isBounded.subset_closedBall 0
  have hp : 0 < max r 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨max r 1,hp,fun x => ?_⟩
  rw [mul_comm, ← div_le_iff₀ hp]
  exact le_gauge_of_subset_closedBall ha hp.le
    (hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))

theorem area_haar : (volume : Measure V).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

theorem state_haar : (volume : Measure State).IsAddHaarMeasure := by
  have := area_haar
  rw [Measure.volume_eq_prod]
  infer_instance

variable {p : V → ℝ}

namespace Shape

theorem at_zero (hp : Shape p) : p 0 = 0 := by
  simpa using hp.hom (r := 0) le_rfl 0

theorem pos (hp : Shape p) {x : V} (hx : x ≠ 0) : 0 < p x := by
  obtain ⟨R,hR,hr⟩ := hp.bound
  exact pos_of_mul_pos_right ((norm_pos_iff.mpr hx).trans_le (hr x)) hR.le

theorem sublevel (hp : Shape p) (r : ℝ) : IsCompact {x | p x ≤ r} := by
  obtain ⟨R,hR,hr⟩ := hp.bound
  apply (isCompact_closedBall (0 : V) (R*r)).of_isClosed_subset
    (isClosed_le hp.cont continuous_const)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hr x).trans (mul_le_mul_of_nonneg_left hx hR.le)

theorem body_closed (hp : Shape p) : IsClosed (body p) :=
  isClosed_le (hp.cont.add (hp.cont.comp continuous_neg)) continuous_const

theorem body_compact (hp : Shape p) : IsCompact (body p) := by
  apply (hp.sublevel 2).of_isClosed_subset hp.body_closed
  intro x hx
  exact (le_add_of_nonneg_right (hp.nn (-x))).trans hx

theorem body_nhds (hp : Shape p) : body p ∈ 𝓝 (0 : V) := by
  have ho := isOpen_lt (hp.cont.add (hp.cont.comp continuous_neg))
    (continuous_const (y := (2:ℝ)))
  exact mem_of_superset (ho.mem_nhds (by simp [hp.at_zero] : (0:V) ∈
    {x | p x + p (-x) < 2})) (fun x h => (show p x + p (-x) < 2 from h).le)

theorem area_pos (hp : Shape p) : 0 < volume (body p) := by
  have := area_haar
  exact Measure.measure_pos_of_mem_nhds _ hp.body_nhds

theorem area_ne_top (hp : Shape p) : volume (body p) ≠ ⊤ :=
  hp.body_compact.measure_lt_top.ne

theorem prob (hp : Shape p) : IsProbabilityMeasure (uniformOn (body p)) := by
  constructor
  rw [uniformOn, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hp.area_pos.ne' hp.area_ne_top

theorem convex_body (hp : Shape p) : Convex ℝ (body p) := by
  intro x hx y hy a b ha hb hab
  change p x + p (-x) ≤ 2 at hx
  change p y + p (-y) ≤ 2 at hy
  change p (a • x + b • y) + p (-(a • x + b • y)) ≤ 2
  rw [neg_add, ← smul_neg, ← smul_neg]
  refine (add_le_add (hp.add _ _) (hp.add _ _)).trans ?_
  rw [hp.hom ha,hp.hom hb,hp.hom ha,hp.hom hb]
  linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb, hab]

theorem strict_ae (hp : Shape p) :
    ∀ᵐ x ∂(volume : Measure V), x ∈ body p → p x + p (-x) < 2 := by
  have := area_haar
  have hnull := hp.convex_body.addHaar_frontier volume
  have h : ∀ᵐ x ∂(volume : Measure V), x ∉ frontier (body p) := by
    simpa [ae_iff] using hnull
  filter_upwards [h] with x hx hx'
  have hi : x ∈ interior (body p) := by
    by_contra hn
    exact hx ⟨subset_closure hx',hn⟩
  have hc : Continuous (fun r : ℝ => r • x) := by fun_prop
  have he := (hc.continuousAt (x := 1)).eventually
    (isOpen_interior.eventually_mem (by simpa using hi : (1 : ℝ) • x ∈ interior (body p)))
  have hg : ∀ᶠ r in 𝓝[>] (1:ℝ), 1 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hs⟩ := (hg.and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  have hle : p (r • x) + p (-(r • x)) ≤ 2 := (show r • x ∈ body p from interior_subset hs)
  have hr' : 0 ≤ r := by linarith
  rw [← smul_neg,hp.hom hr',hp.hom hr',← mul_add] at hle
  apply lt_of_mul_lt_mul_left _ hr'
  linarith

end Shape
end GaugePlane
