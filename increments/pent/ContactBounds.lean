import InnerTriangle

/- Barycentric restrictions for a genuine failure. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Chord
open Pair Slide
variable {P : Set E} {F : E → ℝ} {M u v w r s t : ℝ} {a b c x y z : E}

lemma Centered.excess (h : Centered P F a b c u v w) (H : Separator P F M)
    (hx : free P F x) (hy : free P F y) (hz : free P F z)
    (hs : r+s+t=3) (he : r • a + s • b + t • c = x+y+z)
    (hr : 20*r ≤ 73*u) (hh : 20*s ≤ 73*v) (hk : 20*t ≤ 73*w) : False := by
  let i := (73*u-20*r)/13
  let j := (73*v-20*s)/13
  let k := (73*w-20*t)/13
  have hi : 0 ≤ i := div_nonneg (sub_nonneg.mpr hr) (by norm_num)
  have hj : 0 ≤ j := div_nonneg (sub_nonneg.mpr hh) (by norm_num)
  have hl : 0 ≤ k := div_nonneg (sub_nonneg.mpr hk) (by norm_num)
  have hw : i+j+k=1 := by unfold i j k;linarith only [h.unit,hs]
  have ht : i • a+j • b+k • c ∈ P := by
    have hp : Normalize.xy j k ∈ S := ⟨hj,hl,by change j+k≤1;linarith only [hi,hw]⟩
    have hv := pt_mem H.hp.2.1 h.ha.1 h.hb.1 h.hc.1 hp
    change (1-(j+k)) • a + j • b + k • c ∈ P at hv
    rwa [show 1-(j+k)=i by linarith only [hw]] at hv
  apply H.exclude hx hy hz ht
  rw [triple,ray,← he,← h.avg,← Nat.cast_smul_eq_nsmul ℝ]
  ext l
  simp only [i,j,k,PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

lemma Centered.upper (h : Centered P F a b c u v w) (H : Separator P F M)
    (hu : u ≤ v) (hv : v ≤ w) :
    u < 20/73 ∧ w < 60/73 ∧ (v < 20/73 ∨ w < 40/73) := by
  refine ⟨?_,?_,?_⟩
  · by_contra! hn
    apply h.excess H h.ha h.hb h.hc (r:=1) (s:=1) (t:=1) (by norm_num) (by simp)
    all_goals linarith
  · by_contra! hn
    apply h.excess H h.hc h.hc h.hc (r:=0) (s:=0) (t:=3) (by norm_num)
      (by rw [zero_smul,zero_smul,zero_add,zero_add];ext l;
          simp only [PiLp.smul_apply,PiLp.add_apply,smul_eq_mul];ring)
    all_goals linarith only [h.hu,h.hv,hn]
  by_contra! hn
  apply h.excess H h.hb h.hc h.hc (r:=0) (s:=1) (t:=2) (by norm_num)
    (by rw [zero_smul,zero_add,one_smul,two_smul,add_assoc])
  all_goals linarith only [h.hu,hn.1,hn.2]

def Restricted (P : Set E) :=
  ∃ (A : Finset E) (a b c : E) (u v w : ℝ),
    Contacts P A ∧ A.card = 3 ∧ a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ det a b c ≠ 0 ∧
    Aligned P a b c u v w ∧ 1/101 < u ∧ u < 20/73 ∧ w < 60/73 ∧
    (v < 20/73 ∨ w < 40/73) ∧
    anchor P '' P ⊆ interior (cell a b c) ∧
    volume.real P ≤ 10000*volume.real (cell a b c) ∧
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ P, anchor P z ∉ segment ℝ x y) ∧
    Thin P 3 A ∧ Avoid P 3 A (13/20) ∧
    ∃ s t r, Trio P a b c s t r ∧ Encloses P s t r ∧ Crowded P s t r

theorem forces_restricted (hp : IsPentagon P) (h : ¬ Published P 5) : Restricted P := by
  have h' : ¬ Mix P 5 := fun hm => h ((published_iff hp _).mpr hm)
  obtain ⟨A,F,M,hg⟩ := gap hp h'
  obtain ⟨a,ha,b,hb,c,hc,u,v,w,ht⟩ := Pair.sort hg.pts
  obtain ⟨hu,_,_,_,hcard⟩ := strict_contacts hg ha hb hc ht
  have hf (x) (hx : x ∈ A) : free P F x := ⟨hg.pts.inside hx,(hg.vanish _ hx).self_of_nhds⟩
  have hz : Centered P F a b c u v w :=
    ⟨hf a ha,hf b hb,hf c hc,hu,hu.trans_le ht.left,(hu.trans_le ht.left).trans_le ht.right,
      ht.unit,ht.avg⟩
  have H := separate hg
  obtain ⟨h₁,h₂,h₃⟩ := hz.upper H ht.left ht.right
  have hk := Gap.thin (k:=3) hg
  obtain ⟨s,t,r,hT,hs⟩ := ht.trio
  refine ⟨A,a,b,c,u,v,w,hg.pts,hcard,ha,hb,hc,hz.det_ne H,ht,(hz.lower H).1,h₁,h₂,h₃,
    hz.inside H,hz.area H,fun _ hx _ hy _ => H.avoids (hf _ hx) (hf _ hy),
    hk,avoid hp hk (by norm_num) (by norm_num),s,t,r,hT,hs,?_⟩
  have hm := hT.available ha hb hc
  intro x hx y hy
  obtain ⟨p,hp',rfl⟩ := hm x hx
  obtain ⟨q,hq',rfl⟩ := hm y hy
  simpa using hk.pair hp hp' hq'

theorem five_of_excluded (hp : IsPentagon P) (h : ¬ Restricted P) : Published P 5 :=
  Classical.byContradiction (fun hf => h (forces_restricted hp hf))

theorem bounded_counts :
    AllPentagons ↔ ∀ P, IsPentagon P →
      Published P 3 ∧ Published P 4 ∧ (Restricted P → Published P 5) := by
  rw [refined_counts]
  constructor
  · rintro h P hp
    obtain ⟨a,b,c⟩ := h P hp
    exact ⟨a,b,fun _ => Classical.byContradiction fun hf => hf (c (forces_triangle hp hf))⟩
  intro h P hp
  obtain ⟨a,b,c⟩ := h P hp
  exact ⟨a,b,fun _ => Classical.byContradiction fun hf => hf (c (forces_restricted hp hf))⟩

end PentMix.Table.Chord
