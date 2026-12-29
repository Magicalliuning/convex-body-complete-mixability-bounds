import JointBudget

/- Capacity of all admissible weighted pairings supported on a
specified measurable subset of the pentagon. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.LocalAreas
open Pair Slide
variable {P U : Set E} {A : Finset E} {k l : ℕ}
  {p : Fin l → Fin k → E} {w : Fin l → E → ℝ}

lemma Routing.total_load (h : Routing P A p w) (hp : IsPentagon P) (i : Fin l) :
    (∫ x in P, load (sumFor P (p i)) (w i) x) = 2 * ∫ x in P, w i x := by
  let s := sumFor P (p i)
  let D := lens P s
  have hc : IsCompact D := lens_compact hp.1 s
  have hm := hc.measurableSet
  have hsub : D ⊆ P := inter_subset_left
  have hi : IntegrableOn (w i) D volume := by
    apply (integrableOn_const (μ:=volume) (C:=(2:ℝ)) hc.measure_lt_top.ne).mono'
    · exact (h.meas i).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (h.nn i x)]
    exact h.top i x
  have hj : IntegrableOn (fun x => w i (s-x)) D volume := by
    apply (integrableOn_const (μ:=volume) (C:=(2:ℝ)) hc.measure_lt_top.ne).mono'
    · exact ((h.meas i).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (h.nn i _)]
    exact h.top i _
  have restrict (f : E → ℝ) (hz : ∀ x ∉ D, f x=0) :
      (∫ x in P, f x) = ∫ x in D, f x := by
    have he : D.indicator f = f := by
      funext x
      by_cases hx : x ∈ D
      · exact indicator_of_mem hx _
      exact (indicator_of_notMem hx _).trans (hz x hx).symm
    have hk := setIntegral_indicator (s:=P) (f:=f) (μ:=volume) hm
    rw [he,inter_eq_self_of_subset_right hsub] at hk
    exact hk
  rw [restrict _ (h.load_zero i),restrict _ (h.off i)]
  unfold load
  rw [integral_add hi hj,refl_int,two_mul]

def Contains (P : Set E) (k : ℕ) (A : Finset E) (U : Set E) :=
  ∀ q : Fin k → E, (∀ j, q j ∈ A) → lens P (sumFor P q) ⊆ U

theorem universal_cap (hp : IsPentagon P) (h : Routing P A p w)
    (hm : MeasurableSet U) (hu : U ⊆ P) (hh : Contains P k A U) :
    weight P w ≤ volume.real U := by
  have hi (i) : IntegrableOn (load (sumFor P (p i)) (w i)) P volume := by
    simpa only [mul_one] using h.integrable i hp.1 (continuous_const (y:=(1:ℝ)))
  let K := U.indicator (fun _ => (2:ℝ))
  have hj : IntegrableOn K P volume :=
    (integrableOn_const hp.1.measure_lt_top.ne).indicator hm
  have he : (∫ x in P, ∑ i, load (sumFor P (p i)) (w i) x) ≤ ∫ x in P, K x := by
    apply integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)) hj
    filter_upwards [h.capacity] with x hx
    by_cases hk : x ∈ U
    · rw [show K x = 2 from indicator_of_mem hk _]
      exact hx
    have hz (i) : load (sumFor P (p i)) (w i) x = 0 :=
      h.load_zero i _ fun hl => hk (hh _ (h.terms i) hl)
    rw [show K x = 0 from indicator_of_notMem hk _]
    simp only [hz,Finset.sum_const_zero,le_refl]
  unfold K at he
  rw [integral_finsetSum _ (fun i _ => hi i),setIntegral_indicator hm,
    inter_eq_self_of_subset_right hu,setIntegral_const,smul_eq_mul] at he
  simp only [h.total_load hp,← Finset.mul_sum] at he
  unfold weight
  linarith only [he]

theorem not_good (hp : IsPentagon P) (ha : Contacts P A) (hm : MeasurableSet U)
    (hu : U ⊆ P) (hh : Contains P k A U) (hs : ((k+2:ℕ):ℝ)*volume.real U < 2*volume.real P) :
    ¬ Good P k := by
  intro h
  obtain ⟨l,p,w,hw,he⟩ := h A ha
  exact (he.trans (mul_le_mul_of_nonneg_left (universal_cap hp hw hm hu hh)
    (Nat.cast_nonneg _))).not_gt hs

end PentMix.Table.LocalAreas
