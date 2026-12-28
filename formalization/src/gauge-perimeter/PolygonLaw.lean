import PlaneCover
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/- Uniform area in row one and flat split parameter in (0,2).
   One measure-preserving transformation generates both other rows. -/
noncomputable section
open MeasureTheory Set Filter
namespace GaugePlane
variable {p : V → ℝ}

def params (p : V → ℝ) : Measure State :=
  (volume (body p))⁻¹ • (volume (Ioo (0:ℝ) 2))⁻¹ • volume.restrict (domain p)

def surface (p : V → ℝ) : Set Triple :=
  {v | (∑ i, v i) = 0 ∧ (∑ i, p (v i)) = 2}

def Solves (p : V → ℝ) : Prop :=
  ∃ π : Measure Triple, IsProbabilityMeasure π ∧
    (∀ i, π.map (fun v => v i) = uniformOn (body p)) ∧ ∀ᵐ v ∂π, v ∈ surface p

theorem surface_closed (hp : Shape p) : IsClosed (surface p) := by
  have hc : Continuous (fun v : Triple => ∑ i, p (v i)) :=
    continuous_finsetSum _ fun i _ => hp.cont.comp (continuous_apply i)
  exact (isClosed_eq (by fun_prop : Continuous (fun v : Triple => ∑ i, v i))
    continuous_const).inter (isClosed_eq hc continuous_const)

theorem fst_params (p : V → ℝ) : MeasurePreserving Prod.fst (params p) (uniformOn (body p)) := by
  refine ⟨measurable_fst,?_⟩
  have h₁ : volume (Ioo (0:ℝ) 2) ≠ 0 := by rw [Real.volume_Ioo]; norm_num
  have h₂ : volume (Ioo (0:ℝ) 2) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  rw [params,domain,Measure.volume_eq_prod V ℝ,← Measure.prod_restrict,Measure.map_smul,
    Measure.map_smul,Measure.map_fst_prod,Measure.restrict_apply_univ,smul_smul,
    smul_smul,mul_assoc,
    ENNReal.inv_mul_cancel h₁ h₂,mul_one,uniformOn]

theorem params_prob (hp : Shape p) : IsProbabilityMeasure (params p) := by
  have := hp.prob
  constructor
  have he := congrArg (fun μ : Measure V => μ univ) (fst_params p).map_eq
  simp only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
    measure_univ] at he
  exact he

def orbit (T : State → State) (w : State) : Triple :=
  ![w.1,(T w).1,(T (T w)).1]

theorem orbit_meas {T : State → State} (hm : Measurable T) : Measurable (orbit T) := by
  apply measurable_pi_lambda
  intro i
  fin_cases i
  · exact measurable_fst
  · exact hm.fst
  · exact (hm.comp hm).fst

theorem orbit_law {T : State → State} (hm : MeasurePreserving T (params p) (params p))
    (i : Fin 3) : ((params p).map (orbit T)).map (fun v => v i) = uniformOn (body p) := by
  rw [Measure.map_map (measurable_pi_apply i) (orbit_meas hm.measurable)]
  fin_cases i
  · exact (fst_params p).map_eq
  · exact ((fst_params p).comp hm).map_eq
  · exact ((fst_params p).comp (hm.comp hm)).map_eq

namespace Polygon
variable (P : Polygon p)

theorem orbit_surface {T : State → State} (h : ∀ i, EqOn T (P.trans i) (P.cell i))
    {w : State} (hw : w ∈ ⋃ i, P.cell i) : orbit T w ∈ surface p := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hw
  have h₁ := h i hi
  have h₂ := h (P.perm i) (P.cell_step hi)
  obtain ⟨y,z,hu⟩ := hi
  have e₁ : P.trans i w = (y,shift i.1.val i.2.1.val w.1) := hu.step_eq
  have e₂ : P.trans (P.perm i) (y,shift i.1.val i.2.1.val w.1) =
      (z,shift i.2.1.val i.2.2.val y) := hu.cycle.step_eq
  change (∑ i, orbit T w i) = 0 ∧ (∑ i, p (orbit T w i)) = 2
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  change w.1 + (T w).1 + (T (T w)).1 = 0 ∧ p w.1 + p (T w).1 + p (T (T w)).1 = 2
  rw [h₁,h₂,e₁,e₂]
  exact ⟨hu.fit.sum,hu.fit.perimeter hu.one.1⟩

theorem solves (P : Polygon p) : Solves p := by
  have := params_prob P.geom
  obtain ⟨T,hT,h⟩ := P.assemble
  have hm : MeasurePreserving T (params p) (params p) :=
    (hT.smul_measure (volume (Ioo (0:ℝ) 2))⁻¹).smul_measure (volume (body p))⁻¹
  have ho := orbit_meas hm.measurable
  refine ⟨(params p).map (orbit T),Measure.isProbabilityMeasure_map ho.aemeasurable,
    orbit_law hm,?_⟩
  apply (ae_map_iff ho.aemeasurable (surface_closed P.geom).measurableSet).mpr
  apply Measure.ae_smul_measure
  apply Measure.ae_smul_measure
  apply (ae_restrict_iff' (P.geom.body_closed.measurableSet.prod measurableSet_Ioo)).mpr
  filter_upwards [P.cells_ae.mem_iff] with w hw hd
  exact P.orbit_surface h (hw.mp hd)

end Polygon
end GaugePlane
