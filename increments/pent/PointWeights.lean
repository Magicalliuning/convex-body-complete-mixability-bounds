import ContactBounds

/- The original contact packing argument weighted whole lenses by
constants. Here the weight can vary measurably along an oriented pair.
Both endpoint loads enter the same pointwise inequality. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.LocalAreas
open Pair Slide
variable {P : Set E} {k l : ℕ} {A : Finset E} {F : E → ℝ} {M : ℝ}
  {p : Fin l → Fin k → E} {w : Fin l → E → ℝ}

def load (s : E) (w : E → ℝ) (x : E) := w x + w (s-x)

structure Routing (P : Set E) (A : Finset E) (p : Fin l → Fin k → E)
    (w : Fin l → E → ℝ) : Prop where
  terms : ∀ i j, p i j ∈ A
  meas : ∀ i, Measurable (w i)
  nn : ∀ i x, 0 ≤ w i x
  top : ∀ i x, w i x ≤ 2
  off : ∀ i x, x ∉ lens P (sumFor P (p i)) → w i x = 0
  capacity : ∀ᵐ x ∂volume.restrict P, ∑ i, load (sumFor P (p i)) (w i) x ≤ 2

def weight (P : Set E) (w : Fin l → E → ℝ) := ∑ i, ∫ x in P, w i x

lemma int_mul {U : Set E} {g f : E → ℝ} (hg : Measurable g)
    (h₀ : ∀ x, 0 ≤ g x) (h₁ : ∀ x, g x ≤ 2) (hf : IntegrableOn f U volume) :
    IntegrableOn (fun x => g x * f x) U volume := by
  apply (hf.norm.const_mul (2:ℝ)).mono'
  · exact hg.aestronglyMeasurable.mul hf.aestronglyMeasurable
  filter_upwards with x
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h₀ x)]
  exact mul_le_mul_of_nonneg_right (h₁ x) (abs_nonneg _)

lemma Routing.load_zero (h : Routing P A p w) (i : Fin l) (x : E)
    (hx : x ∉ lens P (sumFor P (p i))) : load (sumFor P (p i)) (w i) x = 0 := by
  let s := sumFor P (p i)
  have he : s-x ∉ lens P s := by
    change x ∉ reflect s ⁻¹' lens P s
    rw [reflected]
    exact hx
  rw [load,h.off i x hx,h.off i (s-x) he,zero_add]

lemma Routing.integrable (h : Routing P A p w) (i : Fin l) (hp : IsCompact P)
    (hf : Continuous F) :
    IntegrableOn (fun x => load (sumFor P (p i)) (w i) x * F x) P volume := by
  have hi := hf.continuousOn.integrableOn_compact (μ:=volume) hp
  simp only [load,add_mul]
  exact (int_mul (h.meas i) (h.nn i) (h.top i) hi).add
    (int_mul ((h.meas i).comp (measurable_const.sub measurable_id))
      (fun _ => h.nn _ _) (fun _ => h.top _ _) hi)

lemma Routing.edge (h : Routing P A p w) (hg : Gap P (k+2) A F M) (i : Fin l) :
    M * (∫ x in P, w i x) ≤ ∫ x in P, load (sumFor P (p i)) (w i) x * F x := by
  let s := sumFor P (p i)
  let D := lens P s
  have hc : IsCompact D := lens_compact hg.hp.1 s
  have hm := hc.measurableSet
  have hsub : D ⊆ P := inter_subset_left
  have hw : (∫ x in P, w i x) = ∫ x in D, w i x := by
    have ht : D.indicator (w i) = w i := by
      funext x
      by_cases hx : x ∈ D
      · exact indicator_of_mem hx _
      exact (indicator_of_notMem hx _).trans (h.off i x hx).symm
    have hh := setIntegral_indicator (s:=P) (f:=w i) (μ:=volume) hm
    rw [ht,inter_eq_self_of_subset_right hsub] at hh
    exact hh
  have hv : (∫ x in P, load s (w i) x * F x) = ∫ x in D, load s (w i) x * F x := by
    let G := fun x => load s (w i) x * F x
    have ht : D.indicator G = G := by
      funext x
      by_cases hx : x ∈ D
      · exact indicator_of_mem hx _
      rw [indicator_of_notMem hx]
      change 0 = load s (w i) x * F x
      rw [h.load_zero i x hx,zero_mul]
    have hh := setIntegral_indicator (s:=P) (f:=G) (μ:=volume) hm
    rw [ht,inter_eq_self_of_subset_right hsub] at hh
    exact hh
  rw [hw,hv]
  have hi : IntegrableOn F D volume := hg.cont.continuousOn.integrableOn_compact hc
  have hi' : IntegrableOn (fun x => F (s-x)) D volume :=
    (hg.cont.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact hc
  have hw' : IntegrableOn (w i) D volume := by
    apply (integrableOn_const (μ:=volume) (C:=(2:ℝ)) hc.measure_lt_top.ne).mono'
    · exact (h.meas i).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (h.nn i x)]
    exact h.top i x
  have h₁ := int_mul (h.meas i) (h.nn i) (h.top i) hi
  have h₂ := int_mul (h.meas i) (h.nn i) (h.top i) hi'
  have h₃ : IntegrableOn (fun x => w i (s-x) * F x) D volume :=
    int_mul ((h.meas i).comp (measurable_const.sub measurable_id))
      (fun _ => h.nn _ _) (fun _ => h.top _ _) hi
  have he := setIntegral_mono_on (hw'.const_mul M) (h₁.add h₂) hm (by
    intro x hx
    have ht := hg.pair (p:=p i) (fun j => ⟨hg.pts.inside (h.terms i j),
      (hg.vanish _ (h.terms i j)).self_of_nhds⟩) x hx.1 hx.2
    change M ≤ F x + F (s-x) at ht
    change M * w i x ≤ w i x * F x + w i x * F (s-x)
    rw [mul_comm M,← mul_add]
    exact mul_le_mul_of_nonneg_left ht (h.nn _ _))
  have ht := refl_int P s (fun x => w i x * F (s-x))
  simp only [sub_sub_cancel] at ht
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add h₁ h₂] at he
  simp only [load,add_mul]
  rw [integral_add h₁ h₃,ht]
  exact he

theorem weighted_budget (hg : Gap P (k+2) A F M) (h : Routing P A p w) :
    M * weight P w ≤ 2 * ∫ x in P, F x := by
  have hi (i) := h.integrable i hg.hp.1 hg.cont
  rw [weight,Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h.edge hg i))
  rw [← integral_finsetSum _ (fun i _ => hi i),← integral_const_mul]
  apply integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i))
    ((hg.cont.continuousOn.integrableOn_compact hg.hp.1).const_mul _)
  filter_upwards [h.capacity] with x hx
  change (∑ i, load (sumFor P (p i)) (w i) x * F x) ≤ 2*F x
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hx (hg.nn x)

theorem scarce (hg : Gap P (k+2) A F M) :
    ∃ B : ℝ, ((k+2:ℕ):ℝ)*B < 2*volume.real P ∧
      ∀ (l : ℕ) (p : Fin l → Fin k → E) (w : Fin l → E → ℝ),
        Routing P A p w → weight P w ≤ B := by
  refine ⟨2 * (∫ x in P, F x) / M,?_,?_⟩
  · rw [← mul_div_assoc,div_lt_iff₀ hg.pos]
    linarith only [hg.small]
  intro l p w h
  rw [le_div_iff₀ hg.pos,mul_comm]
  exact weighted_budget hg h

end PentMix.Table.LocalAreas
