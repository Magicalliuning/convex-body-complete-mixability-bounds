import LargeRows
import Mathlib.Tactic.IntervalCases

/- One joint probability, all coordinate laws, and the prescribed vector sum.
The compact simultaneous-moment argument is applied to every marginal. -/
noncomputable section
open MeasureTheory Set CentralInterval SquareFan
namespace ParaShell

def center (ν : Measure Plane) := ∫ x, x ∂ν
def Joint (n : ℕ) (ν : Measure Plane) (s : Plane) : Prop :=
  ∃ π : Measure (Fin n → Plane), IsProbabilityMeasure π ∧
    (∀ i, π.map (fun x => x i) = ν) ∧ ∀ᵐ x ∂π, ∑ i, x i = s

def CompletelyMixable (n : ℕ) (ν : Measure Plane) : Prop := Joint n ν (n • center ν)

def cube (n : ℕ) := {v : Fin n → Plane | (∀ i, v i ∈ Big) ∧ ∑ i, v i = 0}

variable {n : ℕ} {ν : Measure Plane}

lemma compact_box (r : ℝ) : IsCompact (boxQ r) := isCompact_Icc.prod isCompact_Icc

lemma compact_cube (n : ℕ) : IsCompact (cube n) := by
  exact (isCompact_pi_infinite (fun _ : Fin n => compact_box (11/10))).inter_right
    (isClosed_eq (by fun_prop : Continuous (fun v : Fin n → Plane => ∑ i, v i)) continuous_const)

lemma box_int [IsFiniteMeasure ν] {r : ℝ} (hs : ∀ᵐ x ∂ν, x ∈ boxQ r)
    {E : Type} [NormedAddCommGroup E] {F : Plane → E} (hc : Continuous F) :
    Integrable F ν := by
  have hi := hc.continuousOn.integrableOn_compact (compact_box r) (μ := ν)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at hi

lemma cyclic_test [NeZero n] (f : Fin n → BoundedContinuousFunction Plane ℝ) (m : ℝ)
    (hm : ∀ v ∈ cube n, m ≤ ∑ i, f i (v i)) :
    TestN n (fun x => (∑ i, f i x) - m) := by
  intro v hv he
  have step (k : Fin n) : m ≤ ∑ i, f i (v (i+k)) := by
    apply hm (fun i => v (i+k))
    exact ⟨fun i => hv _,(Equiv.sum_comp (Equiv.addRight k) v).trans he⟩
  have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => step k)
  rw [Finset.sum_comm] at h
  have ee (i : Fin n) : (∑ k, f i (v (i+k))) = ∑ j, f i (v j) :=
    Equiv.sum_comp (Equiv.addLeft i) (fun j => f i (v j))
  simp_rw [ee] at h
  rw [Finset.sum_sub_distrib,Finset.sum_comm]
  exact sub_nonneg.mpr h

theorem joint_of_test (hn : 0 < n) (ν : Measure Plane) [IsProbabilityMeasure ν]
    (h : ∀ F : Plane → ℝ, Continuous F → TestN n F → 0 ≤ ∫ x, F x ∂ν) :
    Joint n ν 0 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hd : ∀ f : Fin n → BoundedContinuousFunction Plane ℝ, ∃ v ∈ cube n,
      ∑ i, f i (v i) ≤ ∑ i, ∫ x, f i x ∂ν := by
    intro f
    let φ := fun v : Fin n → Plane => ∑ i, f i (v i)
    have hc : Continuous φ := by unfold φ; fun_prop
    have he : (cube n).Nonempty := ⟨fun _ => 0,fun _ => sub_big zero_in,by simp⟩
    obtain ⟨v,hv,hm⟩ := (compact_cube n).exists_isMinOn he hc.continuousOn
    have ht := cyclic_test f (φ v) (fun _ hw => hm hw)
    have hb := h _ (by fun_prop) ht
    have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (fun x => f i x) ν :=
      (f i).integrable ν
    rw [integral_sub (integrable_finsetSum _ hi) (integrable_const _),
      integral_finsetSum _ hi,integral_const,probReal_univ,one_smul] at hb
    exact ⟨v,hv,sub_nonneg.mp hb⟩
  obtain ⟨π,hπ,hs,hm⟩ := JointMoment.joint (compact_cube n) (fun _ => ν) hd
  exact ⟨π,hπ,hm,hs.mono (fun _ hx => hx.2)⟩

theorem joint_window (ν : Measure Plane) [IsProbabilityMeasure ν]
    (h : ∀ F : Plane → ℝ, Continuous F → Minor F → 0 ≤ ∫ x, F x ∂ν)
    (hn : 3 ≤ n) (hl : n < 6) : Joint n ν 0 := by
  apply joint_of_test (by omega)
  intro F hc ht
  apply h F hc
  interval_cases n
  · exact triple_minor hc ht
  · exact four_minor hc ht
  · exact five_minor hc ht

end ParaShell
