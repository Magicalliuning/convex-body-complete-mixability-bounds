import AreaCeiling

/- All properties below refer to a single contact set and its ordered
three-point representation of the centroid. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.LocalAreas
open Pair Slide Chord
variable {P : Set E} {k : ℕ} {A : Finset E} {F : E → ℝ} {M : ℝ}

def Residue (P : Set E) (k : ℕ) :=
  ∃ (A : Finset E) (a b c : E) (u v w : ℝ),
    Contacts P A ∧ a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ Aligned P a b c u v w ∧
    Insufficient P k A ∧ Thin P k A ∧
    (k = 2 → Avoid P 2 A (1/2) ∧
      12*volume.real (cell a b c) < 11*volume.real P ∧
      (1/4 ≤ u → 4*score4 u v w*volume.real (cell a b c) < volume.real P)) ∧
    (k = 3 → Avoid P 3 A (13/20) ∧ A.card = 3 ∧ det a b c ≠ 0 ∧
      1/101 < u ∧ u < 20/73 ∧ w < 60/73 ∧ (v < 20/73 ∨ w < 40/73) ∧
      anchor P '' P ⊆ interior (cell a b c) ∧
      volume.real P ≤ 10000 * volume.real (cell a b c) ∧
      73*volume.real (cell a b c) < 60*volume.real P ∧
      (1/5 ≤ u → 2/5 ≤ w → 5*score5 u v w*volume.real (cell a b c) < volume.real P))

theorem from_gap (hg : Gap P (k+2) A F M) : Residue P k := by
  obtain ⟨a,ha,b,hb,c,hc,u,v,w,ht⟩ := Pair.sort hg.pts
  have h : Insufficient P k A := scarce hg
  have hk := Gap.thin hg
  refine ⟨A,a,b,c,u,v,w,hg.pts,ha,hb,hc,ht,h,hk,?_,?_⟩
  · rintro rfl
    exact ⟨avoid hg.hp hk (by norm_num) (by norm_num),four_ceiling hg.hp h ha hb hc ht,
      four_corners hg.hp h ha hb hc ht⟩
  rintro rfl
  have hv := avoid hg.hp hk (t:=13/20) (by norm_num) (by norm_num)
  obtain ⟨hu,_,_,_,hcard⟩ := strict_contacts hg ha hb hc ht
  have hf (x) (hx : x ∈ A) : free P F x := ⟨hg.pts.inside hx,(hg.vanish _ hx).self_of_nhds⟩
  have hz : Centered P F a b c u v w :=
    ⟨hf a ha,hf b hb,hf c hc,hu,hu.trans_le ht.left,(hu.trans_le ht.left).trans_le ht.right,
      ht.unit,ht.avg⟩
  have H := separate hg
  obtain ⟨h₁,h₂,h₃⟩ := hz.upper H ht.left ht.right
  exact ⟨hv,hcard,hz.det_ne H,(hz.lower H).1,h₁,h₂,h₃,hz.inside H,hz.area H,
    five_ceiling hg.hp hv hg.pts ha hb hc,five_corners hg.hp h ha hb hc ht⟩

theorem forces_residue (hp : IsPentagon P) (h : ¬ Published P (k+2)) : Residue P k := by
  obtain ⟨_,_,_,hg⟩ := gap hp (fun hm => h ((published_iff hp _).mpr hm))
  exact from_gap hg

theorem same_pentagon (hp : IsPentagon P) :
    (∃ n : ℕ, 3 ≤ n ∧ ¬ Published P n) ↔
    ∃ k ∈ Icc (1:ℕ) 3, Residue P k ∧ ¬ Published P (k+2) := by
  constructor
  · intro h
    obtain ⟨n,hn,hn',hf⟩ := (bad_count P hp).mp h
    have he : ¬ Published P (n-2+2) := by
      rw [Nat.sub_add_cancel (by omega)]
      exact fun h' => hf ((published_iff hp _).mp h')
    exact ⟨n-2,⟨by omega,by omega⟩,forces_residue hp he,he⟩
  rintro ⟨k,hk,_,hf⟩
  exact ⟨k+2,by have := hk.1;omega,hf⟩

theorem all_iff_residue :
    AllPentagons ↔ ∀ P, IsPentagon P → ∀ k ∈ Icc (1:ℕ) 3, Residue P k → Published P (k+2) := by
  constructor
  · intro h P hp k hk _
    exact (published_iff hp _).mpr (all_iff.mp h P hp _ (by have := hk.1;omega))
  intro h
  apply all_iff.mpr
  intro P hp n hn
  apply (published_iff hp n).mp
  by_contra hf
  obtain ⟨k,hk,hk',hf'⟩ := (same_pentagon hp).mp ⟨n,hn,hf⟩
  exact hf' (h P hp k hk hk')

end PentMix.Table.LocalAreas
