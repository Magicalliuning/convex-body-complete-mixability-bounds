import PLens

/- A formula for the part consumed by two successive reflections.
The last term restores the overlap of the two forbidden regions. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Pair
variable {P : Set E} {s t : E} {k : ℕ} {A : Finset E}

def shared (P : Set E) (s t : E) := lens P t ∩ lens P s

def paired (P : Set E) (s t : E) : ℝ :=
  volume.real (lens P s) + volume.real (lens P t)
    - 2 * volume.real (shared P s t) + volume.real (lens (shared P s t) t)

lemma remainder_formula (P : Set E) (s t : E) :
    lens (remaining P s) t = lens P t \ (shared P s t ∪ reflect t ⁻¹' shared P s t) := by
  ext x
  simp only [remaining,shared,lens,mem_sdiff,mem_preimage,mem_union,mem_inter_iff,reflect,
    sub_sub_cancel]
  tauto

lemma forbidden (P : Set E) (s t : E) :
    shared P s t ∪ reflect t ⁻¹' shared P s t ⊆ lens P t := by
  apply union_subset inter_subset_left
  exact (preimage_mono (show shared P s t ⊆ lens P t from inter_subset_left)).trans
    (reflected P t).subset

lemma pair_formula (hp : IsPentagon P) (s t : E) :
    volume.real P - volume.real (residue P [s,t]) = paired P s t := by
  have hm := hp.1.measurableSet
  have hi : MeasurableSet (shared P s t) := (measurable hm t).inter (measurable hm s)
  have hj := hi.preimage (flip t).measurable
  have hf := forbidden P s t
  have hr : volume.real (reflect t ⁻¹' shared P s t) = volume.real (shared P s t) := by
    unfold Measure.real
    rw [(flip t).measure_preimage hi.nullMeasurableSet]
  have hi' := finite_part hp ((subset_union_left.trans hf).trans inter_subset_left)
  have hj' := finite_part hp ((subset_union_right.trans hf).trans inter_subset_left)
  have hu := measureReal_union_add_inter hj hi' hj'
  change volume.real (shared P s t ∪ reflect t ⁻¹' shared P s t) +
      volume.real (lens (shared P s t) t) = _ at hu
  have hx : MeasurableSet (remaining P s) := hm.diff (measurable hm s)
  have he : remaining P s ⊆ P := sdiff_subset
  have h₁ := measureReal_sdiff (μ:=volume) (show lens P s ⊆ P from inter_subset_left)
    (measurable hm s) hp.1.measure_lt_top.ne
  have h₂ := measureReal_sdiff (μ:=volume)
    (show lens (remaining P s) t ⊆ remaining P s from inter_subset_left)
    (measurable hx t) (finite_part hp he)
  rw [remainder_formula] at h₂
  rw [measureReal_sdiff hf (hi.union hj) (finite_part hp inter_subset_left)] at h₂
  change volume.real (remaining P s) = _ at h₁
  change volume.real P - volume.real (remaining P s \ lens (remaining P s) t) = _
  rw [remainder_formula,paired]
  linarith only [h₁,h₂,hu,hr]

lemma paired_lower (P : Set E) (s t : E) :
    volume.real (lens P s) + volume.real (lens P t)
      - 2 * volume.real (shared P s t) ≤ paired P s t :=
  le_add_of_nonneg_right measureReal_nonneg

lemma Thin.pair (hp : IsPentagon P) (h : Thin P k A)
    {p q : Fin k → E} (hp' : ∀ i, p i ∈ A) (hq' : ∀ i, q i ∈ A) :
    ((k+2:ℕ):ℝ) * paired P (sumFor P p) (sumFor P q) < 2 * volume.real P := by
  obtain ⟨B,hB,hg⟩ := h
  have he := hg [p,q] (by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact hp'
    exact hq')
  rw [← pair_formula hp]
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_lt hB

/-- One order is enough. Either prefix may repeat points. -/
def Two (P : Set E) (k : ℕ) :=
  ∀ A, Contacts P A → ∃ p q : Fin k → E, (∀ i, p i ∈ A) ∧ (∀ i, q i ∈ A) ∧
    2*volume.real P ≤ ((k+2:ℕ):ℝ) * paired P (sumFor P p) (sumFor P q)

theorem Two.mix (hp : IsPentagon P) (h : Two P k) : Mix P (k+2) := by
  by_contra hf
  obtain ⟨_,_,_,hg⟩ := gap hp hf
  obtain ⟨_,_,hp',hq',hv⟩ := h _ hg.pts
  exact (hg.thin.pair hp hp' hq').not_ge hv

theorem five (hp : IsPentagon P) (h : Two P 3) : Published P 5 :=
  (published_iff hp 5).mpr (h.mix hp)

end PentMix.Pair
