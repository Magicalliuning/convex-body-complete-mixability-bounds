import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import PentagonBase

/-! Adapted from the author’s earlier Lean work on symmetric convex bodies
and regular polygons. The compact positive representation argument is
used for arbitrary positive arity and arbitrary prescribed sums. -/
noncomputable section

open MeasureTheory Set CompactlySupported

namespace PentMix.Dual

/- A pointwise positive test on a vector space of functions can be represented on a
   compact set by a measure. No a priori continuous right inverse is needed. -/
theorem positiveRepresentation {D T : Type} [AddCommGroup D] [Module ℝ D]
    [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [MeasurableSpace T] [BorelSpace T]
    (A : D →ₗ[ℝ] C_c(T, ℝ)) (I : D →ₗ[ℝ] ℝ)
    (pos : ∀ f, (∀ t, 0 ≤ A f t) → 0 ≤ I f)
    (constCases : ∀ r : ℝ, ∃ f, ∀ t, A f t = r) :
    ∃ μ : Measure T, IsFiniteMeasure μ ∧ ∀ f, (∫ t, A f t ∂μ) = I f := by
  have eqI {u v : D} (e : A u = A v) : I u = I v := by
    apply le_antisymm
    · have h := pos (v - u) (by rw [map_sub, e, sub_self]; exact fun _ => le_rfl)
      rwa [map_sub, sub_nonneg] at h
    · have h := pos (u - v) (by rw [map_sub, e, sub_self]; exact fun _ => le_rfl)
      rwa [map_sub, sub_nonneg] at h
  let B (u : A.range) : D := Classical.choose u.property
  have AB (u : A.range) : A (B u) = (u : C_c(T, ℝ)) := Classical.choose_spec u.property
  let G : A.range →ₗ[ℝ] ℝ := {
    toFun := fun u => I (B u)
    map_add' := fun u v => by
      rw [← map_add]
      apply eqI
      rw [AB, map_add, AB, AB]
      rfl
    map_smul' := fun r u => by
      change I (B (r • u)) = r • I (B u)
      rw [← map_smul]
      apply eqI
      rw [AB, map_smul, AB]
      rfl }
  let F : C_c(T, ℝ) →ₗ.[ℝ] ℝ := ⟨A.range, G⟩
  let s : PointedCone ℝ C_c(T, ℝ) := {
    carrier := {g | 0 ≤ g}
    zero_mem' := by change (0 : C_c(T, ℝ)) ≤ 0; exact le_rfl
    add_mem' := by
      intro g h hg hh
      change 0 ≤ g + h
      exact add_nonneg hg hh
    smul_mem' := by
      rintro ⟨c, hc⟩ g hg
      change 0 ≤ c • g
      change 0 ≤ g at hg
      exact fun t => mul_nonneg hc (hg t) }
  have hs : ∀ x : F.domain, (x : C_c(T, ℝ)) ∈ s → 0 ≤ F x := by
    intro x hx
    change 0 ≤ I (B x)
    apply pos
    intro t
    rw [AB]
    exact (show 0 ≤ (x : C_c(T, ℝ)) from hx) t
  have hd : ∀ y, ∃ x : F.domain, (x : C_c(T, ℝ)) + y ∈ s := by
    intro y
    obtain ⟨b, hb⟩ := isCompact_univ.bddBelow_image (map_continuous y).continuousOn
    obtain ⟨u, hu⟩ := constCases (-b)
    refine ⟨⟨A u, u, rfl⟩, ?_⟩
    change (0 : C_c(T, ℝ)) ≤ A u + y
    intro t
    change 0 ≤ A u t + y t
    rw [hu]
    have he : b ≤ y t := hb ⟨t, mem_univ _, rfl⟩
    linarith
  obtain ⟨g, hg, hgpos⟩ := riesz_extension s F hs hd
  let L : C_c(T, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ g hgpos
  refine ⟨RealRMK.rieszMeasure L, inferInstance, fun f => ?_⟩
  rw [RealRMK.integral_rieszMeasure]
  change g (A f) = I f
  let u : A.range := A.rangeRestrict f
  exact (show g (A f) = I (B u) from hg u).trans (eqI (AB u))


variable {n : ℕ} {P : Set E} {s : E}

def slice (n : ℕ) (P : Set E) (s : E) : Set (Fin n → E) :=
  {x | (∀ i, x i ∈ P) ∧ ∑ i, x i = s}

lemma compactSlice (hP : IsCompact P) : IsCompact (slice n P s) := by
  have hc : Continuous (fun x : Fin n → E => ∑ i, x i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  exact (isCompact_pi_infinite fun _ : Fin n => hP).inter_right
    (isClosed_eq hc continuous_const)

def Test (n : ℕ) (P : Set E) (s : E) : Prop :=
  ∀ f : C(E, ℝ), (∀ x ∈ slice n P s, 0 ≤ ∑ i, f (x i)) →
    0 ≤ ∫ x, f x ∂uniformOn P

abbrev Tests (n : ℕ) := Fin n → C(E, ℝ)

def evalSum (n : ℕ) (K : Set E) (s : E) [CompactSpace (slice n K s)] :
    Tests n →ₗ[ℝ] C_c(slice n K s, ℝ) where
  toFun f := {
    toFun := fun t => ∑ i, f i (t.val i)
    continuous_toFun := continuous_finsetSum _ fun i _ =>
      (map_continuous (f i)).comp ((continuous_apply i).comp continuous_subtype_val)
    hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
  map_add' f g := by
    ext t
    change (∑ i, (f i (t.val i) + g i (t.val i))) =
      (∑ i, f i (t.val i)) + ∑ i, g i (t.val i)
    exact Finset.sum_add_distrib
  map_smul' r f := by
    ext t
    change (∑ i, r • f i (t.val i)) = r • ∑ i, f i (t.val i)
    exact (Finset.smul_sum ..).symm

def intSum (n : ℕ) (ν : Measure (E)) (hint : ∀ f : C(E, ℝ), Integrable f ν) :
    Tests n →ₗ[ℝ] ℝ where
  toFun f := ∑ i, ∫ x, f i x ∂ν
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => integral_add (hint (f i)) (hint (g i))
  map_smul' r f := by
    change (∑ i, ∫ x, r • f i x ∂ν) = r • ∑ i, ∫ x, f i x ∂ν
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => integral_smul _ _

def oneTest (i : Fin n) (f : C(E, ℝ)) : Tests n := fun j => if i = j then f else 0

lemma oneTest_sum (i : Fin n) (f : C(E, ℝ)) (x : Fin n → E) :
    (∑ j, oneTest i f j (x j)) = f (x i) := by
  rw [Finset.sum_eq_single i]
  · simp [oneTest]
  · intro b _ hb
    simp [oneTest, Ne.symm hb]
  · simp

lemma oneTest_integral {ν : Measure (E)} (hint : ∀ f : C(E, ℝ), Integrable f ν)
    (i : Fin n) (f : C(E, ℝ)) : intSum n ν hint (oneTest i f) = ∫ x, f x ∂ν := by
  change (∑ j, ∫ x, oneTest i f j x ∂ν) = _
  rw [Finset.sum_eq_single i]
  · simp [oneTest]
  · intro b _ hb
    simp [oneTest, Ne.symm hb]
  · simp

lemma family_nonneg [NeZero n] (hint : ∀ f : C(E, ℝ), Integrable f (uniformOn P))
    (hs : Test n P s) (f : Tests n)
    (hf : ∀ t : slice n P s, 0 ≤ ∑ i, f i (t.val i)) :
    0 ≤ intSum n (uniformOn P) hint f := by
  have h : 0 ≤ ∫ x, (∑ i, f i) x ∂uniformOn P := by
    apply hs
    intro x hx
    simp only [ContinuousMap.sum_apply]
    rw [Finset.sum_comm]
    have he (i : Fin n) : (∑ j, f i (x j)) = ∑ j, f i (x (i+j)) :=
      (Equiv.sum_comp (Equiv.addLeft i) (fun j => f i (x j))).symm
    simp_rw [he]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun j _ => hf ⟨fun i => x (i+j), ?_, ?_⟩
    · exact fun i => hx.1 _
    · exact (Equiv.sum_comp (Equiv.addRight j) x).trans hx.2
  simp only [ContinuousMap.sum_apply] at h
  rw [integral_finsetSum _ (fun i _ => hint (f i))] at h
  exact h

theorem joint_of_test [NeZero n] (hP : IsPentagon P) (hs : Test n P s) : Joint P n s := by
  let _ : CompactSpace (slice n P s) := isCompact_iff_compactSpace.mp (compactSlice hP.1)
  have hint : ∀ f : C(E, ℝ), Integrable f (uniformOn P) :=
    fun f => integrable_unif hP (map_continuous f)
  have hc : ∀ r : ℝ, ∃ f, ∀ t, evalSum n P s f t = r := by
    intro r
    refine ⟨oneTest 0 (ContinuousMap.const _ r), fun t => ?_⟩
    exact oneTest_sum 0 (ContinuousMap.const _ r) t.val
  obtain ⟨ρ, hρ, hrepr⟩ := positiveRepresentation (evalSum n P s)
    (intSum n (uniformOn P) hint) (family_nonneg hint hs) hc
  let p : slice n P s → (Fin n → E) := Subtype.val
  have hp : Measurable p := measurable_subtype_coe
  have hu := uniform_probability hP
  have hm (i : Fin n) : (ρ.map p).map (fun x => x i) = uniformOn P := by
    rw [Measure.map_map (measurable_pi_apply i) hp]
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    rw [integral_map ((measurable_pi_apply i).comp hp).aemeasurable
      (map_continuous f).aestronglyMeasurable]
    have h := hrepr (oneTest i f.toContinuousMap)
    rw [oneTest_integral] at h
    refine Eq.trans ?_ h
    exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
      (oneTest_sum i f.toContinuousMap t.val).symm)
  have hprob : IsProbabilityMeasure (ρ.map p) := by
    refine ⟨?_⟩
    have h := congrArg (fun μ : Measure E => μ Set.univ) (hm 0)
    simpa only [Measure.map_apply (measurable_pi_apply (0 : Fin n)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ] using h
  refine ⟨ρ.map p, hprob, hm, ?_⟩
  have cont : Continuous (fun x : Fin n → E => ∑ i, x i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  rw [ae_map_iff hp.aemeasurable (isClosed_eq cont continuous_const).measurableSet]
  exact Filter.Eventually.of_forall fun t => t.property.2

theorem test_of_joint [NeZero n] (hP : IsPentagon P) (hj : Joint P n s) : Test n P s := by
  obtain ⟨μ,hμ,hm,hz⟩ := hj
  intro f hf
  have hu : ∀ᵐ y ∂uniformOn P, y ∈ P :=
    by
      rw [uniformOn, ae_iff, Measure.smul_apply]
      rw [ae_iff.mp (ae_restrict_mem (μ := (volume : Measure E)) hP.1.measurableSet), smul_zero]
  have hmem : ∀ᵐ x ∂μ, ∀ i, x i ∈ P := by
    refine ae_all_iff.mpr fun i => ae_of_ae_map (measurable_pi_apply i).aemeasurable ?_
    rw [hm]
    exact hu
  have hpos : 0 ≤ ∫ x, ∑ i, f (x i) ∂μ :=
    integral_nonneg_of_ae ((hmem.and hz).mono fun x h => hf x h)
  have hi (i : Fin n) : Integrable (fun x => f (x i)) μ := by
    have hh : Integrable f (μ.map (fun x => x i)) := by
      rw [hm]
      exact integrable_unif hP (map_continuous f)
    exact (integrable_map_measure hh.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).mp hh
  have he (i : Fin n) : (∫ x, f (x i) ∂μ) = ∫ y, f y ∂uniformOn P := by
    rw [← hm i]
    exact (integral_map (μ := μ) (φ := fun x => x i) (f := f)
      (measurable_pi_apply i).aemeasurable (map_continuous f).aestronglyMeasurable).symm
  rw [integral_finsetSum _ (f := fun i (x : Fin n → E) => f (x i)) (fun i _ => hi i)] at hpos
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpos
  exact nonneg_of_mul_nonneg_right hpos (Nat.cast_pos.mpr (NeZero.pos n))

theorem joint_iff_test [NeZero n] (hP : IsPentagon P) : Joint P n s ↔ Test n P s :=
  ⟨test_of_joint hP, joint_of_test hP⟩

end PentMix.Dual
