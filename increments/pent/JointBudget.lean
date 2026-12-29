import PointWeights

/- One geometric test for counts three, four and five. A fixed pair
of successive deletions is a special case of the weighted test. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.LocalAreas
open Pair Slide
variable {P : Set E} {A : Finset E} {k : ℕ} {p q : Fin k → E}

def Insufficient (P : Set E) (k : ℕ) (A : Finset E) :=
  ∃ B : ℝ, ((k+2:ℕ):ℝ)*B < 2*volume.real P ∧
    ∀ (l : ℕ) (p : Fin l → Fin k → E) (w : Fin l → E → ℝ),
      Routing P A p w → weight P w ≤ B

def Good (P : Set E) (k : ℕ) :=
  ∀ A, Contacts P A → ∃ (l : ℕ) (p : Fin l → Fin k → E) (w : Fin l → E → ℝ),
    Routing P A p w ∧ 2*volume.real P ≤ ((k+2:ℕ):ℝ)*weight P w

def unit (S : Set E) : E → ℝ := S.indicator (fun _ => 1)

lemma unit_mass {S : Set E} (hm : MeasurableSet S) (hs : S ⊆ P) :
    (∫ x in P, unit S x) = volume.real S := by
  rw [unit,setIntegral_indicator hm,inter_eq_self_of_subset_right hs,setIntegral_const,
    smul_eq_mul,mul_one]

lemma unit_load (R : Set E) (s x : E) :
    load s (unit (lens R s)) x = 2*unit (lens R s) x := by
  have h : s-x ∈ lens R s ↔ x ∈ lens R s := by
    change x ∈ reflect s ⁻¹' lens R s ↔ _
    rw [reflected]
  by_cases hx : x ∈ lens R s
  · norm_num [load,unit,hx,h.mpr hx]
  simp [load,unit,hx,mt h.mp hx]

theorem recover_pair (hp : IsPentagon P) (ha : ∀ i, p i ∈ A) (hb : ∀ i, q i ∈ A) :
    ∃ w : Fin 2 → E → ℝ, Routing P A ![p,q] w ∧
      weight P w = paired P (sumFor P p) (sumFor P q) := by
  let s := sumFor P p
  let t := sumFor P q
  let U := lens P s
  let R := Pair.remaining P s
  let V := lens R t
  have hu : MeasurableSet U := Pair.measurable hp.1.measurableSet s
  have hr : MeasurableSet R := hp.1.measurableSet.diff hu
  have hv : MeasurableSet V := Pair.measurable hr t
  have hR : R ⊆ P := sdiff_subset
  have hV : V ⊆ R := inter_subset_left
  have hU : U ⊆ P := inter_subset_left
  have hsub : V ⊆ lens P t := inter_subset_inter hR (preimage_mono hR)
  refine ⟨![unit U,unit V],?_,?_⟩
  · constructor
    · intro i
      fin_cases i
      · exact ha
      exact hb
    · intro i
      fin_cases i
      · exact measurable_const.indicator hu
      exact measurable_const.indicator hv
    · intro i x
      fin_cases i <;> simp [unit,indicator] <;> split <;> norm_num
    · intro i x
      fin_cases i <;> simp [unit,indicator] <;> split <;> norm_num
    · intro i x hx
      fin_cases i
      · exact indicator_of_notMem (show x ∉ U from hx) (fun _ => (1:ℝ))
      exact indicator_of_notMem (mt (@hsub x) hx) (fun _ => (1:ℝ))
    filter_upwards with x
    rw [Fin.sum_univ_two]
    change load s (unit (lens P s)) x + load t (unit (lens R t)) x ≤ 2
    rw [unit_load,unit_load]
    change 2*unit U x + 2*unit V x ≤ 2
    by_cases hx : x ∈ U
    · have hx' : x ∉ V := fun h => (hV h).2 hx
      simp [unit,hx,hx']
    by_cases hx' : x ∈ V <;> simp [unit,hx,hx']
  rw [weight,Fin.sum_univ_two]
  change (∫ x in P, unit U x)+(∫ x in P, unit V x) = paired P s t
  rw [unit_mass hu hU,unit_mass hv (hV.trans hR),← pair_formula hp]
  change volume.real U + volume.real V = volume.real P-volume.real (R \ V)
  rw [measureReal_sdiff hV hv (finite_part hp hR)]
  have he : volume.real R = volume.real P-volume.real U :=
    measureReal_sdiff hU hu hp.1.measure_lt_top.ne
  rw [he]
  ring

theorem Good.published (hp : IsPentagon P) (h : Good P k) : Published P (k+2) := by
  apply (published_iff hp _).mpr
  by_contra hf
  obtain ⟨A,F,M,hg⟩ := gap hp hf
  obtain ⟨B,hB,hb⟩ := scarce hg
  obtain ⟨l,p,w,hw,he⟩ := h A hg.pts
  exact (he.trans (mul_le_mul_of_nonneg_left (hb l p w hw) (Nat.cast_nonneg _))).not_gt hB

theorem from_two (hp : IsPentagon P) (h : Two P k) : Good P k := by
  intro A hA
  obtain ⟨p,q,hp',hq',he⟩ := h _ hA
  obtain ⟨w,hw,hw'⟩ := recover_pair hp hp' hq'
  exact ⟨_,_,w,hw,by rw [hw'];exact he⟩

def Pending (P : Set E) (k : ℕ) :=
  (∃ A, Contacts P A ∧ Insufficient P k A ∧ Thin P k A ∧
    (k=3 → A.card=3)) ∧ (k=3 → Chord.Restricted P)

theorem necessary (hp : IsPentagon P) (h : ¬ Published P (k+2)) : Pending P k := by
  obtain ⟨A,F,M,hg⟩ := gap hp (fun hm => h ((published_iff hp _).mpr hm))
  refine ⟨⟨A,hg.pts,scarce hg,Gap.thin hg,?_⟩,?_⟩
  · rintro rfl
    exact Chord.contacts_three hg
  rintro rfl
  exact Chord.forces_restricted hp h

theorem joint_reduction :
    AllPentagons ↔ ∀ P, IsPentagon P → ∀ k ∈ Icc (1:ℕ) 3, Pending P k → Published P (k+2) := by
  constructor
  · intro h P hp k hk _
    exact (published_iff hp _).mpr (all_iff.mp h P hp _ (by have := hk.1;omega))
  intro h
  apply all_iff.mpr
  intro P hp
  apply (mix_all_iff P).mpr
  have ht (k : ℕ) (hk : k ∈ Icc (1:ℕ) 3) : Mix P (k+2) := by
    apply (published_iff hp _).mp
    exact Classical.byContradiction fun hf => hf (h P hp k hk (necessary hp hf))
  exact ⟨ht 1 (by norm_num),ht 2 (by norm_num),ht 3 (by norm_num)⟩

theorem sufficient (h : ∀ P, IsPentagon P → ∀ k ∈ Icc (1:ℕ) 3, Good P k) : AllPentagons :=
  joint_reduction.mpr (fun P hp k hk _ => (h P hp k hk).published hp)

end PentMix.Table.LocalAreas
