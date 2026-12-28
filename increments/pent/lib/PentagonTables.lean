import PentagonDual
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! The common barycentric coordinates construction in integral form.
Compare Grunspan, Zenodo 25563853, §§3 and 8.  This version works for
arbitrary arity and an arbitrary prescribed vector sum. -/
noncomputable section
open MeasureTheory Set
namespace PentMix
namespace Table
variable {n : ℕ} {P : Set E} {s : E}

abbrev R2 := E

def S : Set R2 := {p | 0 ≤ (p 0) ∧ 0 ≤ (p 1) ∧ (p 0) + (p 1) ≤ 1}

theorem compact_S : IsCompact S := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toHomeomorph
  have hb : IsCompact (e ⁻¹' {x | ∀ i, x i ∈ Icc (0:ℝ) 1}) :=
    e.isCompact_preimage.mpr (isCompact_pi_infinite fun _ => isCompact_Icc)
  apply hb.of_isClosed_subset
  · have h (i : Fin 2) : Continuous (fun x : E => x i) := PiLp.continuous_apply _ _ _
    exact (isClosed_le continuous_const (h 0)).inter
      ((isClosed_le continuous_const (h 1)).inter
        (isClosed_le ((h 0).add (h 1)) continuous_const))
  · rintro p ⟨h,k,l⟩
    change ∀ i : Fin 2, p i ∈ Icc (0:ℝ) 1
    intro i
    fin_cases i
    · exact ⟨h, by change p 0 ≤ 1; linarith⟩
    · exact ⟨k, by change p 1 ≤ 1; linarith⟩

def pt (a b c : E) (u : R2) : E :=
  (1 - ((u 0) + (u 1))) • a + (u 0) • b + (u 1) • c

theorem cont_pt (a b c : E) : Continuous (pt a b c) := by
  unfold pt
  fun_prop

theorem pt_mem {a b c : E} (hP : Convex ℝ P) (ha : a ∈ P) (hb : b ∈ P)
    (hc : c ∈ P) {u : R2} (hu : u ∈ S) : pt a b c u ∈ P := by
  let v : Fin 3 → E := ![a,b,c]
  let w : Fin 3 → ℝ := ![1-((u 0)+(u 1)),(u 0),(u 1)]
  have hn : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact sub_nonneg.mpr hu.2.2
    · exact hu.1
    · exact hu.2.1
  have he : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_three]
    change 1 - ((u 0) + (u 1)) + (u 0) + (u 1) = 1
    abel
  have hv : ∀ i ∈ Finset.univ, v i ∈ P := by
    intro i _
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have h := hP.sum_mem hn he hv
  rw [Fin.sum_univ_three] at h
  exact h

theorem interpolate {a b c : Fin n → E} (hp : Convex ℝ P)
    (ha : a ∈ Dual.slice n P s) (hb : b ∈ Dual.slice n P s) (hc : c ∈ Dual.slice n P s)
    {u : R2} (hu : u ∈ S) :
    (fun i => pt (a i) (b i) (c i) u) ∈ Dual.slice n P s := by
  refine ⟨fun i => pt_mem hp (ha.1 i) (hb.1 i) (hc.1 i) hu, ?_⟩
  simp only [pt, Finset.sum_add_distrib, ← Finset.smul_sum, ha.2, hb.2, hc.2]
  rw [← add_smul, ← add_smul, show 1-((u 0)+(u 1))+(u 0)+(u 1)=1 by abel, one_smul]

def tri (f : C(E, ℝ)) (a b c : E) : ℝ := ∫ u in S, f (pt a b c u)

theorem tri_nonneg (hP : Convex ℝ P) {f : C(E, ℝ)}
    (hf : ∀ x ∈ Dual.slice n P s, 0 ≤ ∑ i, f (x i)) {a b c : Fin n → E}
    (ha : a ∈ Dual.slice n P s) (hb : b ∈ Dual.slice n P s) (hc : c ∈ Dual.slice n P s) :
    0 ≤ ∑ i, tri f (a i) (b i) (c i) := by
  have hi (i : Fin n) : Integrable (fun u => f (pt (a i) (b i) (c i) u))
      (volume.restrict S) :=
    ((map_continuous f).comp (cont_pt _ _ _)).continuousOn.integrableOn_compact compact_S
  unfold tri
  rw [← integral_finsetSum _ (f := fun i u => f (pt (a i) (b i) (c i) u)) (fun i _ => hi i)]
  exact integral_nonneg_of_ae ((ae_restrict_mem compact_S.measurableSet).mono
    fun _ hu => hf _ (interpolate hP ha hb hc hu))

theorem joint_of_tables [NeZero n] (hP : IsPentagon P) {ι : Type} [Fintype ι]
    (a b c : ι → Fin n → E) (w : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, a j ∈ Dual.slice n P s)
    (hb : ∀ j, b j ∈ Dual.slice n P s) (hc : ∀ j, c j ∈ Dual.slice n P s)
    (hcov : ∀ f : C(E, ℝ), (∫ x in P, f x) =
       ∑ j, w j * ∑ i, tri f (a j i) (b j i) (c j i)) :
    Joint P n s := by
  apply Dual.joint_of_test hP
  intro f hf
  rw [uniformOn, integral_smul_measure, smul_eq_mul, hcov]
  exact mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw j) (tri_nonneg hP.2.1 hf (ha j) (hb j) (hc j)))

end Table
end PentMix
