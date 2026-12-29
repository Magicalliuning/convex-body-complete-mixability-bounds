import SupportCap

/- A measurable set hitting at least one end of every admissible
reflection pair bounds the total weight, regardless of overlap or
how the weights are split between the ends. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.LocalAreas
open Pair Slide
variable {P U : Set E} {A : Finset E} {k l : ℕ}
  {p : Fin l → Fin k → E} {w : Fin l → E → ℝ}

def Hits (P : Set E) (k : ℕ) (A : Finset E) (U : Set E) :=
  ∀ q : Fin k → E, (∀ j, q j ∈ A) → ∀ x ∈ P, ∀ y ∈ P, x+y=sumFor P q → x ∈ U ∨ y ∈ U

lemma load_int (h : Routing P A p w) (hp : IsPentagon P) (i : Fin l) :
    IntegrableOn (load (sumFor P (p i)) (w i)) P volume := by
  simpa only [mul_one] using h.integrable i hp.1 (continuous_const (y:=(1:ℝ)))

lemma load_symm (s : E) (w : E → ℝ) (x : E) : load s w (s-x) = load s w x := by
  simp only [load,sub_sub_cancel,add_comm]

lemma Routing.half (h : Routing P A p w) (hp : IsPentagon P)
    (hm : MeasurableSet U) (hh : Hits P k A U) (i : Fin l) :
    (∫ x in P, w i x) ≤ ∫ x in P ∩ U, load (sumFor P (p i)) (w i) x := by
  let s := sumFor P (p i)
  let f := load s (w i)
  let D := lens P s
  have hd : MeasurableSet D := Pair.measurable hp.1.measurableSet s
  have hi : IntegrableOn f P volume := load_int h hp i
  have hf : ∀ x, 0 ≤ f x := fun x => add_nonneg (h.nn i x) (h.nn i _)
  have hsub : D ⊆ P := inter_subset_left
  have hit : D ⊆ (D ∩ U) ∪ (D ∩ reflect s ⁻¹' U) := by
    intro x hx
    rcases hh _ (h.terms i) x hx.1 (s-x) hx.2 (by change x+(s-x)=s;abel) with l|r
    · exact Or.inl ⟨hx,l⟩
    exact Or.inr ⟨hx,r⟩
  have hj : IntegrableOn f D volume := hi.mono_set hsub
  have hr : MeasurableSet (reflect s ⁻¹' U) := hm.preimage (flip s).measurable
  have hk : (∫ x in D, f x) ≤ ∫ x in D, U.indicator f x + (reflect s ⁻¹' U).indicator f x := by
    apply setIntegral_mono_on hj ((hj.indicator hm).add (hj.indicator hr)) hd
    intro x hx
    simp only [Pi.add_apply]
    rcases hit hx with h₁|h₂
    · rw [indicator_of_mem h₁.2]
      exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => hf _) _)
    rw [indicator_of_mem h₂.2]
    exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ => hf _) _)
  have he : (∫ x in D, (reflect s ⁻¹' U).indicator f x) = ∫ x in D, U.indicator f x := by
    have e : (reflect s ⁻¹' U).indicator f = fun x => U.indicator f (s-x) := by
      funext x
      by_cases hx : s-x ∈ U
      · rw [indicator_of_mem (show x ∈ reflect s ⁻¹' U from hx),indicator_of_mem hx]
        exact (load_symm s _ x).symm
      rw [indicator_of_notMem (show x ∉ reflect s ⁻¹' U from hx),indicator_of_notMem hx]
    rw [e]
    exact refl_int P s _
  rw [integral_add (hj.indicator hm) (hj.indicator hr),he,setIntegral_indicator hm] at hk
  have hx : (∫ x in D, f x) = 2*(∫ x in P, w i x) := by
    have hD : D.indicator f = f := by
      funext x
      by_cases hx : x ∈ D
      · exact indicator_of_mem hx _
      exact (indicator_of_notMem hx _).trans (h.load_zero _ _ hx).symm
    have hz := setIntegral_indicator (s:=P) (f:=f) (μ:=volume) hd
    rw [hD,inter_eq_self_of_subset_right hsub] at hz
    exact hz.symm.trans (h.total_load hp i)
  have hm' : (∫ x in D ∩ U, f x) ≤ ∫ x in P ∩ U, f x :=
    setIntegral_mono_set (hi.mono_set inter_subset_left) (Filter.Eventually.of_forall hf)
      (Filter.Eventually.of_forall (show D ∩ U ⊆ P ∩ U from inter_subset_inter hsub Subset.rfl))
  change (∫ x in P, w i x) ≤ ∫ x in P ∩ U, f x
  linarith only [hm',hk,hx]

theorem hit_bound (hp : IsPentagon P) (h : Routing P A p w) (hm : MeasurableSet U)
    (hh : Hits P k A U) (hu : volume U ≠ ⊤) :
    weight P w ≤ 2*volume.real U := by
  have hi (i) : IntegrableOn (load (sumFor P (p i)) (w i)) (P ∩ U) volume :=
    (load_int h hp i).mono_set inter_subset_left
  have hf := finite_part hp (show P ∩ U ⊆ P from inter_subset_left)
  have he : (∫ x in P ∩ U, ∑ i, load (sumFor P (p i)) (w i) x) ≤
      ∫ _ in P ∩ U, (2:ℝ) := by
    apply integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)) (integrableOn_const hf)
    exact ae_mono (Measure.restrict_mono inter_subset_left le_rfl) h.capacity
  rw [integral_finsetSum _ (fun i _ => hi i),setIntegral_const,smul_eq_mul,mul_comm] at he
  exact le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h.half hp hm hh i))
    (he.trans (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right hu) (by norm_num)))

end PentMix.Table.LocalAreas
