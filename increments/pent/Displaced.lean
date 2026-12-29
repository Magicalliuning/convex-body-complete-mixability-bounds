import ShiftCost

/- Write the proposed intersection of a segment of zeros as
g-(z-g)/100. Three points on its line lead to two free points in a
copy scaled towards z by 197/200. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Chord
open Pair Slide Normalize
variable {P : Set E} {F : E → ℝ} {r s z x y : E} {L R M a b c t : ℝ}

def anchor (P : Set E) (z : E) := (101/100:ℝ) • centroid P - (1/100:ℝ) • z
def along (P : Set E) (z r : E) (t : ℝ) := anchor P z + (197/200*t) • r
def target (P : Set E) (z r : E) (t : ℝ) :=
  shrink z (centroid P) + shrink z (centroid P) + (197/200*t) • r

lemma target_sum (P : Set E) (z r : E) (ht : a+b+c+t=0) :
    triple P (along P z r a) (along P z r b) (along P z r c) = target P z r t := by
  ext j
  simp only [triple,along,anchor,target,shrink,← Nat.cast_smul_eq_nsmul ℝ,
    PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul,Nat.cast_ofNat]
  linear_combination -197/200 * (r j) * ht

lemma target_shrink (he : x+y = centroid P+centroid P+t • r) (z : E) :
    shrink z x + shrink z y = target P z r t := by
  ext j
  have h := congrArg (fun p : E => p j) he
  simp only [target,shrink,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul] at h ⊢
  linear_combination 197/200 * h

lemma Axis.target_ray (H : Axis P r s L R) (hz : z ∈ P)
    (ht : t ∈ Icc (-(124/197)*L) ((124/197)*R)) :
    ∃ w ∈ P, target P z r t = ray P (13/20) w := by
  have hp : centroid P + (197/124*t) • r ∈ P :=
    (H.cut _).mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  refine ⟨(3/65:ℝ) • z + (62/65:ℝ) • (centroid P + (197/124*t) • r),
    H.hp.2.1 hz hp (by norm_num) (by norm_num) (by norm_num),?_⟩
  ext j
  simp only [target,shrink,ray,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
  ring

lemma Axis.along_bound (H : Axis P r s L R) (hz : z ∈ P) (ha : along P z r a ∈ P) :
    197/202*a ∈ Icc (-L) R := by
  apply (H.cut _).mp
  have he : centroid P + (197/202*a) • r =
      (100/101:ℝ) • along P z r a + (1/101:ℝ) • z := by
    ext j
    simp only [along,anchor,PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul]
    ring
  rw [he]
  exact H.hp.2.1 ha hz (by norm_num) (by norm_num) (by norm_num)

lemma displaced_line (h : Separator P F M) (H : Axis P r s L R) (hz : z ∈ P)
    (ha : free P F (along P z r a)) (hb : free P F (along P z r b))
    (hc : free P F (along P z r c)) (ht : a+b+c+t=0) :
    allowed P r (F ∘ shrink z) M t ∧ t ∉ Icc (-(124/197)*L) ((124/197)*R) := by
  have he := target_sum P z r ht
  constructor
  · intro p hp q hq hpq
    exact h.cost ha hb hc (shrink_mem h.hp.2.1 hz hp) (shrink_mem h.hp.2.1 hz hq)
      ((target_shrink hpq z).trans he.symm)
  intro hx
  obtain ⟨w,hw,hw'⟩ := H.target_ray hz hx
  exact h.exclude ha hb hc hw (he.trans hw')

lemma displaced_pair (h : Separator P F M) (H : Axis P r s L R) (hz : z ∈ P)
    (ha : free P F (along P z r a)) (hb : free P F (along P z r b))
    (pa : 0 ≤ a) (pb : b ≤ 0) : False := by
  let u := -3*a
  let v := a-b
  have h₀ := displaced_line (t:=u) h H hz ha ha ha (by unfold u;ring)
  have h₁ := displaced_line (t:=u+v) h H hz ha ha hb (by unfold u v;ring)
  have h₂ := displaced_line (t:=u+v+v) h H hz ha hb hb (by unfold u v;ring)
  have h₃ := displaced_line (t:=u+v+v+v) h H hz hb hb hb (by unfold u v;ring)
  have hg : Spread P r L R (F ∘ shrink z) M u v := by
    refine ⟨h.cont.comp (shrink_cont z),fun _ => h.nn _,h.pos,?_,?_,?_,
      h₀.1,h₁.1,h₂.1,h₃.1⟩
    · unfold v
      linarith only [(H.along_bound hz ha.1).2,(H.along_bound hz hb.1).1,H.length]
    · by_contra! k
      apply h₀.2
      refine ⟨by linarith only [H.aspect.1,k],?_⟩
      unfold u
      linarith only [H.pr,pa]
    by_contra! k
    apply h₃.2
    refine ⟨?_,by linarith only [H.aspect.2,k]⟩
    unfold u v
    linarith only [H.pl,pb]
  exact (h.shrunken hz).not_ge (hg.fifth H).le

theorem Separator.avoids (h : Separator P F M) (hx : free P F x) (hy : free P F y) (hz : z ∈ P) :
    anchor P z ∉ segment ℝ x y := by
  rintro ⟨u,v,hu,hv,he,eq⟩
  by_cases hk : x = y
  · subst y
    rw [← add_smul,he,one_smul] at eq
    subst x
    obtain ⟨r,s,L,R,k,H,_,_⟩ := axis h.hp (show xy 1 0 ≠ 0 by
      intro h'
      have h₀ := congrArg (fun p : E => p 0) h'
      norm_num [xy] at h₀)
    have h₀ : free P F (along P z r 0) := by simpa [along] using hx
    exact displaced_pair h H hz h₀ h₀ le_rfl le_rfl
  obtain ⟨r,s,L,R,k,H,hk',hr⟩ := axis h.hp (sub_ne_zero.mpr hk)
  let a := 200/197*(v*k)
  let b := -(200/197*(u*k))
  have ha : along P z r a = x := by
    rw [along,show 197/200*a = v*k by unfold a;ring,← smul_smul,← hr,← eq]
    ext j
    simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    linear_combination (x j)*he
  have hb : along P z r b = y := by
    rw [along,show 197/200*b = -(u*k) by unfold b;ring,neg_smul,← smul_smul,← hr,← eq]
    ext j
    simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,PiLp.neg_apply,smul_eq_mul]
    linear_combination (y j)*he
  exact displaced_pair h H hz (ha.symm ▸ hx) (hb.symm ▸ hy)
    (by unfold a;positivity) (by unfold b;exact neg_nonpos.mpr (by positivity))

end PentMix.Table.Chord
