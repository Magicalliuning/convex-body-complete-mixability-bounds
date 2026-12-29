import OffsetLens

/- A simultaneous exclusion for all choices of a contact prefix. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Slide
open Pair
variable {P : Set E} {A : Finset E} {k : ℕ} {t : ℝ}

lemma single (hp : IsPentagon P) (h : Thin P k A) {p : Fin k → E}
    (hp' : ∀ i, p i ∈ A) :
    ((k+2:ℕ):ℝ) * volume.real (lens P (sumFor P p)) < 2*volume.real P := by
  obtain ⟨B,hB,hg⟩ := h
  have he := hg [p] (by
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact hp')
  change volume.real P - volume.real (P \ lens P (sumFor P p)) ≤ B at he
  rw [measureReal_sdiff (show lens P (sumFor P p) ⊆ P from inter_subset_left)
    (Pair.measurable hp.1.measurableSet _) hp.1.measure_lt_top.ne,sub_sub_cancel] at he
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_lt hB

def Avoid (P : Set E) (k : ℕ) (A : Finset E) (t : ℝ) :=
  ∀ p : Fin k → E, (∀ i, p i ∈ A) → ∀ x ∈ P, sumFor P p ≠ ray P t x

theorem avoid (hp : IsPentagon P) (h : Thin P k A) (ht : t ∈ Icc (1/2:ℝ) 2)
    (hc : 9 ≤ ((k+2:ℕ):ℝ)*(2-t)^2) : Avoid P k A t := by
  intro p h' x hx he
  have hu := single hp h h'
  rw [he] at hu
  have hl := mul_le_mul_of_nonneg_left (outward hp hx ht) (Nat.cast_nonneg (α:=ℝ) (k+2))
  have hm := mul_le_mul_of_nonneg_right hc (measureReal_nonneg (μ:=volume) (s:=P))
  linarith only [hu,hl,hm]

theorem outside (hp : IsPentagon P) (h : ¬ Published P (k+2)) :
    ∃ A, Contacts P A ∧ Thin P k A ∧
      ∀ t ∈ Icc (1/2:ℝ) 2, 9 ≤ ((k+2:ℕ):ℝ)*(2-t)^2 → Avoid P k A t := by
  obtain ⟨A,_,_,hg⟩ := gap hp (fun hm => h ((published_iff hp _).mpr hm))
  exact ⟨A,hg.pts,hg.thin,fun _ => avoid hp hg.thin⟩

theorem four_outside (hp : IsPentagon P) (h : ¬ Published P 4) :
    ∃ A, Contacts P A ∧ Thin P 2 A ∧ Avoid P 2 A (1/2) := by
  obtain ⟨A,ha,hb,hc⟩ := outside (k:=2) hp h
  exact ⟨A,ha,hb,hc _ (by norm_num) (by norm_num)⟩

theorem five_outside (hp : IsPentagon P) (h : ¬ Published P 5) :
    ∃ A, Contacts P A ∧ Thin P 3 A ∧ Avoid P 3 A (13/20) := by
  obtain ⟨A,ha,hb,hc⟩ := outside (k:=3) hp h
  exact ⟨A,ha,hb,hc _ (by norm_num) (by norm_num)⟩

theorem prefix_test (hp : IsPentagon P) (ht : t ∈ Icc (1/2:ℝ) 2)
    (hc : 9 ≤ ((k+2:ℕ):ℝ)*(2-t)^2)
    (hs : ∀ A, Contacts P A → ∃ p : Fin k → E, (∀ i, p i ∈ A) ∧
      ∃ x ∈ P, sumFor P p = ray P t x) : Published P (k+2) := by
  by_contra hf
  obtain ⟨A,hA,_,ha⟩ := outside hp hf
  obtain ⟨p,hp',x,hx,he⟩ := hs A hA
  exact ha t ht hc p hp' x hx he

end PentMix.Table.Slide
