import AreaLimit
import PolygonLaw
import JointMoment

/- Transfer pointwise minimum inequalities to the limiting compact surface.
   The compact moment theorem then realizes all three prescribed marginals
   simultaneously on that very surface. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace GaugePlane

variable {p : V → ℝ} {q : ℕ → V → ℝ}

theorem row_bound (hp : Shape p) {v : Triple} (hv : v ∈ surface p) (i : Fin 3) :
    p (v i) ≤ 2 := by
  exact (Finset.single_le_sum (s := Finset.univ) (f := fun j => p (v j))
    (fun j _ => hp.nn _) (Finset.mem_univ i)).trans hv.2.le

theorem surface_compact (hp : Shape p) : IsCompact (surface p) :=
  (isCompact_pi_infinite (fun _ : Fin 3 => hp.sublevel 2)).of_isClosed_subset
    (surface_closed hp) (fun _ hv => row_bound hp hv)

abbrev Tests := Fin 3 → BoundedContinuousFunction V ℝ

def evalSum (f : Tests) (v : Triple) : ℝ := ∑ i, f i (v i)
def targetSum (f : Tests) (p : V → ℝ) : ℝ := ∑ i, ∫ x, f i x ∂uniformOn (body p)

theorem eval_cont (f : Tests) : Continuous (evalSum f) :=
  continuous_finsetSum _ fun i _ => (f i).continuous.comp (continuous_apply i)

theorem Solves.minimum (h : Solves p) (hp : Shape p) (f : Tests) :
    ∃ v ∈ surface p, evalSum f v ≤ targetSum f p := by
  obtain ⟨π,hπ,hm,hs⟩ := h
  have := hp.prob
  have hi (i : Fin 3) (_ : i ∈ Finset.univ) : Integrable (fun v : Triple => f i (v i)) π := by
    have ht : MeasurePreserving (fun v : Triple => v i) π (uniformOn (body p)) :=
      ⟨measurable_pi_apply _,hm i⟩
    exact ht.integrable_comp_of_integrable ((f i).integrable _)
  have he (i : Fin 3) : (∫ v, f i (v i) ∂π) = ∫ x, f i x ∂uniformOn (body p) := by
    rw [← hm i,integral_map (measurable_pi_apply i).aemeasurable
      (f i).continuous.aestronglyMeasurable]
  obtain ⟨v,hv,hmin⟩ := (surface_compact hp).exists_isMinOn hs.exists
    (eval_cont f).continuousOn
  refine ⟨v,hv,?_⟩
  have hh := integral_mono_ae (integrable_const (μ := π) (evalSum f v))
    (integrable_finsetSum _ hi) (hs.mono fun _ hw => hmin hw)
  rw [integral_const,probReal_univ,one_smul,integral_finsetSum _ hi] at hh
  simp_rw [he] at hh
  exact hh

namespace Approx

theorem target_limit (h : Approx p q) (f : Tests) :
    Tendsto (fun n => targetSum f (q n)) atTop (𝓝 (targetSum f p)) :=
  tendsto_finsetSum _ fun i _ => h.normalized _ (f i).continuous

theorem limit_surface (h : Approx p q) {v : ℕ → Triple} {w : Triple} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hv : ∀ n, v n ∈ surface (q n))
    (hw : Tendsto (v ∘ φ) atTop (𝓝 w)) : w ∈ surface p := by
  have hi (i : Fin 3) := tendsto_pi_nhds.mp hw i
  constructor
  · have he : Tendsto (fun n => ∑ i, v (φ n) i) atTop (𝓝 (∑ i, w i)) :=
      tendsto_finsetSum _ fun i _ => hi i
    exact tendsto_nhds_unique he
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hv (φ n)).1.symm))
  · have he : Tendsto (fun n => ∑ i, q (φ n) (v (φ n) i)) atTop (𝓝 (∑ i, p (w i))) :=
      tendsto_finsetSum _ fun i _ => h.gauge_limit hφ (hi i)
    exact tendsto_nhds_unique he
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hv (φ n)).2.symm))

theorem minimum (h : Approx p q) (f : Tests) : ∃ w ∈ surface p, evalSum f w ≤ targetSum f p := by
  have he (n : ℕ) := (h.polys n).some.solves.minimum (h.geom n) f
  choose v hv hm using he
  have hb : ∀ n, v n ∈ {x : Triple | ∀ i, x i ∈ {y | p y ≤ 4}} := by
    intro n i
    change p (v n i) ≤ 4
    linarith only [h.upper n (v n i),row_bound (h.geom n) (hv n) i]
  obtain ⟨w,_,φ,hφ,hw⟩ :=
    (isCompact_pi_infinite (fun _ : Fin 3 => h.base.sublevel 4)).tendsto_subseq hb
  refine ⟨w,h.limit_surface hφ.tendsto_atTop hv hw,?_⟩
  exact le_of_tendsto_of_tendsto' (((eval_cont f).tendsto w).comp hw)
    ((h.target_limit f).comp hφ.tendsto_atTop) (fun n => hm (φ n))

end Approx

theorem Shape.solves (hp : Shape p) : Solves p := by
  obtain ⟨q,h⟩ := hp.sequence
  have := hp.prob
  obtain ⟨π,hπ,hs,hm⟩ := JointMoment.joint (surface_compact hp)
    (fun _ : Fin 3 => uniformOn (body p)) h.minimum
  exact ⟨π,hπ,hm,hs⟩

end GaugePlane
