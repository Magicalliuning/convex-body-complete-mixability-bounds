import MatchEnergy

/- A normalized separating function at five copies cannot vanish at two
points on opposite rays. The points need not be the selected contacts. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Chord
open Normalize Slide Pair
variable {P : Set E} {r s x y z : E} {L R M t a b d : ℝ} {F : E → ℝ} {A : Finset E}

def free (P : Set E) (F : E → ℝ) (x : E) := x ∈ P ∧ F x = 0

lemma triple_rule (hg : Gap P 5 A F M) (hx : free P F x) (hy : free P F y) (hz : free P F z) :
    (∀ p ∈ P, ∀ q ∈ P, p+q = triple P x y z → M ≤ F p+F q) ∧
    ∀ w ∈ P, triple P x y z ≠ ray P (13/20) w := by
  let u : Fin 3 → E := ![x,y,z]
  have hu : ∀ i, u i ∈ P ∧ F (u i)=0 := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    exact hz
  have he : sumFor P u = triple P x y z := by rw [sumFor,Fin.sum_univ_three];rfl
  have H := Gap.pair (k:=3) hg hu
  rw [he] at H
  constructor
  · intro p hp q hq h
    have hs : triple P x y z-p = q := by rw [← h,add_sub_cancel_left]
    rw [← hs] at hq ⊢
    exact H p hp hq
  intro w hw h
  have hb := hg.charge (R:=P) Subset.rfl hg.hp.1.measurableSet
    (s:=triple P x y z) (fun p hp => H p hp.1 hp.2)
  rw [h] at hb
  have ha := outward hg.hp hw (t:=13/20) (by norm_num)
  have hs := hg.small
  norm_num at hs
  have hi : (∫ p in lens P (ray P (13/20) w), F p) ≤ ∫ p in P, F p :=
    setIntegral_mono_set (hg.cont.continuousOn.integrableOn_compact hg.hp.1)
      (Filter.Eventually.of_forall hg.nn) (Filter.Eventually.of_forall (fun _ hx => hx.1))
  linarith only [hs,hb,hi,mul_le_mul_of_nonneg_left ha hg.pos.le,
    mul_nonneg hg.pos.le (measureReal_nonneg (μ:=volume) (s:=P))]

lemma on_axis (hg : Gap P 5 A F M) (H : Axis P r s L R)
    (hx : free P F (centroid P+a • r)) (hy : free P F (centroid P+b • r))
    (hz : free P F (centroid P+d • r)) (he : a+b+d+t=0) :
    allowed P r F M t ∧ t ∉ Icc (-(13/20)*L) ((13/20)*R) := by
  have ht := triple_rule hg hx hy hz
  have h : triple P (centroid P+a • r) (centroid P+b • r) (centroid P+d • r) =
      centroid P+centroid P+t • r := by
    ext j
    simp only [triple,← Nat.cast_smul_eq_nsmul ℝ,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,
      smul_eq_mul,Nat.cast_ofNat]
    linear_combination -(r j)*he
  rw [h] at ht
  refine ⟨ht.1,fun hp => ?_⟩
  have hw : centroid P+(20/13*t) • r ∈ P :=
    (H.cut _).mpr ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  apply ht.2 _ hw
  ext j
  simp only [ray,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma line_progression (hg : Gap P 5 A F M) (H : Axis P r s L R)
    (ha : 0 ≤ a) (hb : b ≤ 0) (hx : free P F (centroid P+a • r))
    (hy : free P F (centroid P+b • r)) :
    Progression P r L R F M (-3*a) (a-b) := by
  let u := -3*a
  let v := a-b
  have h₀ := on_axis (t:=u) hg H hx hx hx (by unfold u;ring)
  have h₁ := on_axis (t:=u+v) hg H hx hx hy (by unfold u v;ring)
  have h₂ := on_axis (t:=u+v+v) hg H hx hy hy (by unfold u v;ring)
  have h₃ := on_axis (t:=u+v+v+v) hg H hy hy hy (by unfold u v;ring)
  refine ⟨hg.cont,hg.nn,hg.pos,?_,?_,?_,h₀.1,h₁.1,h₂.1,h₃.1⟩
  · linarith only [((H.cut a).mp hx.1).2,((H.cut b).mp hy.1).1,H.length]
  · by_contra! h
    apply h₀.2
    unfold u
    exact ⟨by linarith only [h,H.aspect.1],by linarith only [ha,H.pr]⟩
  by_contra! h
  apply h₃.2
  unfold u v
  exact ⟨by linarith only [hb,H.pl],by linarith only [h,H.aspect.2]⟩

theorem no_line (hg : Gap P 5 A F M) (hx : free P F x) (hy : free P F y) :
    centroid P ∉ segment ℝ x y := by
  rintro ⟨u,v,hu,hv,hw,hg'⟩
  by_cases h : x=y
  · subst y
    rw [← add_smul,hw,one_smul] at hg'
    subst x
    apply (triple_rule hg hx hx hx).2 (centroid P) hx.1
    ext j
    simp only [triple,ray,← Nat.cast_smul_eq_nsmul ℝ,PiLp.smul_apply,PiLp.sub_apply,
      PiLp.add_apply,smul_eq_mul,Nat.cast_ofNat]
    ring
  obtain ⟨r,s,L,R,k,H,hk,he⟩ := axis hg.hp (sub_ne_zero.mpr h)
  have h₁ : centroid P+(v*k) • r = x := by
    rw [← smul_smul,← he,← hg']
    ext j
    simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    linear_combination (x j)*hw
  have h₂ : centroid P+(-(u*k)) • r = y := by
    rw [neg_smul,← smul_smul,← he,← hg']
    ext j
    simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,PiLp.neg_apply,smul_eq_mul]
    linear_combination (y j)*hw
  have hr := line_progression hg H (mul_nonneg hv hk.le)
    (neg_nonpos.mpr (mul_nonneg hu hk.le)) (h₁.symm ▸ hx) (h₂.symm ▸ hy)
  exact hr.contradiction H (by simpa using hg.small)

end PentMix.Table.Chord
