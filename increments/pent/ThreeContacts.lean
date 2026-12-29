import NoLine

/- Consequences for the five-copy branch of the pentagon reduction. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Chord
open Pair Slide
variable {P : Set E} {A : Finset E} {a b c : E} {u v w M : ℝ} {F : E → ℝ}

lemma no_contact_line (hg : Gap P 5 A F M) (ha : a ∈ A) (hb : b ∈ A) :
    centroid P ∉ segment ℝ a b :=
  no_line hg ⟨hg.pts.inside ha,(hg.vanish _ ha).self_of_nhds⟩
    ⟨hg.pts.inside hb,(hg.vanish _ hb).self_of_nhds⟩

lemma strict_contacts (hg : Gap P 5 A F M) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (ht : Aligned P a b c u v w) :
    0 < u ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ A.card = 3 := by
  have hu := ht.nonneg
  have hv := hu.trans ht.left
  have hw := hv.trans ht.right
  have he := ht.unit
  have hs := ht.avg
  have hp : 0 < u := by
    by_contra! hz
    have hy := le_antisymm hz hu
    rw [hy,zero_smul,zero_add] at hs
    exact no_contact_line hg hb hc ⟨v,w,hv,hw,by linarith only [he,hy],hs⟩
  have hab : a ≠ b := by
    intro h
    apply no_contact_line hg hb hc
    refine ⟨u+v,w,add_nonneg hu hv,hw,he,?_⟩
    rw [add_smul,← hs,h]
  have hac : a ≠ c := by
    intro h
    apply no_contact_line hg hb hc
    refine ⟨v,u+w,hv,add_nonneg hu hw,by linarith only [he],?_⟩
    rw [add_smul,← hs,h]
    abel
  have hbc : b ≠ c := by
    intro h
    apply no_contact_line hg ha hc
    refine ⟨u,v+w,hu,add_nonneg hv hw,by linarith only [he],?_⟩
    rw [add_smul,← hs,h,add_assoc]
  refine ⟨hp,hab,hac,hbc,le_antisymm hg.pts.card ?_⟩
  classical
  have hsub : ({a,b,c} : Finset E) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  simpa [hab,hac,hbc] using Finset.card_le_card hsub

theorem contacts_three (hg : Gap P 5 A F M) : A.card = 3 := by
  obtain ⟨a,ha,b,hb,c,hc,u,v,w,ht⟩ := Pair.sort hg.pts
  exact (strict_contacts hg ha hb hc ht).2.2.2.2

def TriangleTest (P : Set E) :=
  ∃ (A : Finset E) (a b c : E) (u v w : ℝ),
    Contacts P A ∧ A.card = 3 ∧ a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    Aligned P a b c u v w ∧ 0 < u ∧
    (∀ x ∈ A, ∀ y ∈ A, centroid P ∉ segment ℝ x y) ∧
    Thin P 3 A ∧ Avoid P 3 A (13/20) ∧
    ∃ s t r, Trio P a b c s t r ∧ Encloses P s t r ∧ Crowded P s t r

theorem forces_triangle (hp : IsPentagon P) (h : ¬ Published P 5) : TriangleTest P := by
  have h' : ¬ Mix P 5 := fun hm => h ((published_iff hp _).mpr hm)
  obtain ⟨A,F,M,hg⟩ := gap hp h'
  obtain ⟨a,ha,b,hb,c,hc,u,v,w,ht⟩ := Pair.sort hg.pts
  obtain ⟨hu,hab,hac,hbc,hcard⟩ := strict_contacts hg ha hb hc ht
  have hk := Gap.thin (k:=3) hg
  obtain ⟨s,t,r,hT,hs⟩ := ht.trio
  refine ⟨A,a,b,c,u,v,w,hg.pts,hcard,ha,hb,hc,hab,hac,hbc,ht,hu,
    fun _ hx _ hy => no_contact_line hg hx hy,hk,avoid hp hk (by norm_num) (by norm_num),
    s,t,r,hT,hs,?_⟩
  have hm := hT.available ha hb hc
  intro x hx y hy
  obtain ⟨p,hp',rfl⟩ := hm x hx
  obtain ⟨q,hq',rfl⟩ := hm y hy
  simpa using hk.pair hp hp' hq'

theorem five_of_no_triangle (hp : IsPentagon P) (h : ¬ TriangleTest P) : Published P 5 :=
  Classical.byContradiction (fun hf => h (forces_triangle hp hf))

theorem refined_counts :
    AllPentagons ↔ ∀ P, IsPentagon P →
      Published P 3 ∧ Published P 4 ∧ (TriangleTest P → Published P 5) := by
  rw [three_counts]
  constructor
  · intro h P hp
    obtain ⟨a,b,c⟩ := h P hp
    exact ⟨(published_iff hp 3).mpr a,(published_iff hp 4).mpr b,
      fun _ => (published_iff hp 5).mpr c⟩
  intro h P hp
  obtain ⟨a,b,c⟩ := h P hp
  refine ⟨(published_iff hp 3).mp a,(published_iff hp 4).mp b,(published_iff hp 5).mp ?_⟩
  by_contra hf
  exact hf (c (forces_triangle hp hf))

end PentMix.Table.Chord
