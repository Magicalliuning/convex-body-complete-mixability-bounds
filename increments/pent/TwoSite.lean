import PairAdvance

/-! Exact tests for all three short counts using only inequalities at one or
two independently chosen planar sites. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Replace

variable {P : Set E} {f H : C(E, ℝ)} {L : ℝ}

def refl (P : Set E) (s : E) := (2:ℕ) • centroid P - s

def Minor (P : Set E) (f H : C(E, ℝ)) :=
  ∀ x ∈ P, ∀ y ∈ P, H (x+y-centroid P) ≤ f x + f y

def Finish3 (P : Set E) (f H : C(E, ℝ)) :=
  ∀ x ∈ P, 0 ≤ f x + H (refl P x)

def Finish4 (P : Set E) (H : C(E, ℝ)) :=
  ∀ z, H (refl P z) = - H z

def Finish5 (P : Set E) (f H : C(E, ℝ)) :=
  ∀ x ∈ P, ∀ z, 0 ≤ f x + H z + H ((3:ℕ) • centroid P - x - z)

def Terminal (P : Set E) (n : ℕ) (f H : C(E, ℝ)) :=
  (n = 3 ∧ Finish3 P f H) ∨ (n = 4 ∧ Finish4 P H) ∨ (n = 5 ∧ Finish5 P f H)

def TwoSite (P : Set E) (n : ℕ) :=
  ∃ f H : C(E, ℝ), (∫ x, f x ∂uniformOn P) < 0 ∧ Minor P f H ∧ Terminal P n f H

lemma Minor.three (hm : Minor P f H) (he : Finish3 P f H)
    (x : Fin 3 → E) (hx : x ∈ Dual.slice 3 P ((3:ℕ) • centroid P)) :
    0 ≤ ∑ i, f (x i) := by
  have hs := hx.2
  rw [Fin.sum_univ_three] at hs ⊢
  have h₀ : refl P (x 2) = x 0 + x 1 - centroid P := by
    unfold refl
    rw [show (2:ℕ) • centroid P = (3:ℕ) • centroid P - centroid P by
      abel,← hs]
    abel
  have h := he _ (hx.1 2)
  rw [h₀] at h
  linarith only [h,hm _ (hx.1 0) _ (hx.1 1)]

lemma Minor.four (hm : Minor P f H) (he : Finish4 P H)
    (x : Fin 4 → E) (hx : x ∈ Dual.slice 4 P ((4:ℕ) • centroid P)) :
    0 ≤ ∑ i, f (x i) := by
  have hs := hx.2
  rw [Fin.sum_univ_four] at hs ⊢
  have h₀ : refl P (x 0+x 1-centroid P) = x 2+x 3-centroid P := by
    unfold refl
    have heq : (2:ℕ) • centroid P = (4:ℕ) • centroid P - centroid P - centroid P := by
      abel
    rw [heq,← hs]
    abel
  have h := he (x 0 + x 1 - centroid P)
  rw [h₀] at h
  linarith only [h,hm _ (hx.1 0) _ (hx.1 1),hm _ (hx.1 2) _ (hx.1 3)]

lemma Minor.five (hm : Minor P f H) (he : Finish5 P f H)
    (x : Fin 5 → E) (hx : x ∈ Dual.slice 5 P ((5:ℕ) • centroid P)) :
    0 ≤ ∑ i, f (x i) := by
  have hs := hx.2
  rw [Fin.sum_univ_succ,Fin.sum_univ_four] at hs ⊢
  change x 0 + (x 1+x 2+x 3+x 4) = (5:ℕ) • centroid P at hs
  change 0 ≤ f (x 0) + (f (x 1)+f (x 2)+f (x 3)+f (x 4))
  have h₀ : (3:ℕ) • centroid P - x 0 - (x 1+x 2-centroid P) = x 3+x 4-centroid P := by
    have heq : (3:ℕ) • centroid P = (5:ℕ) • centroid P - centroid P - centroid P := by
      abel
    rw [heq,← hs]
    abel
  have h := he _ (hx.1 0) (x 1+x 2-centroid P)
  rw [h₀] at h
  linarith only [h,hm _ (hx.1 1) _ (hx.1 2),hm _ (hx.1 3) _ (hx.1 4)]

theorem TwoSite.refutes (hp : IsPentagon P) {n : ℕ} (hw : TwoSite P n) :
    ¬ Published P n := by
  rintro hs
  obtain ⟨f,H,hf,hm,he⟩ := hw
  rcases he with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact hf.not_ge (Dual.test_of_joint hp ((published_iff hp _).mp hs) f (hm.three h))
  · exact hf.not_ge (Dual.test_of_joint hp ((published_iff hp _).mp hs) f (hm.four h))
  · exact hf.not_ge (Dual.test_of_joint hp ((published_iff hp _).mp hs) f (hm.five h))

structure Envelope (P : Set E) (f H : C(E, ℝ)) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  minor : Minor P f H
  exact_at : ∀ z, ∃ a ∈ P, ∃ b ∈ P, H z = cost f (centroid P) L (a,b) z

def Penalized (P : Set E) (n : ℕ) (f : C(E, ℝ)) (L : ℝ) :=
  ∀ x : Fin n → E, (∀ i, x i ∈ P) →
    0 ≤ (∑ i, f (x i)) + L * ‖(∑ i, x i) - n • centroid P‖

lemma recover {n : ℕ} [NeZero n] (hp : IsPentagon P) (hn : ¬ Published P n) :
    ∃ f H L, (∫ x, f x ∂uniformOn P) < 0 ∧ Envelope P f H L ∧ Penalized P n f L := by
  obtain ⟨f,hf,ht⟩ := strict_failure hp (fun h => hn ((published_iff hp _).mpr h))
  obtain ⟨L,hL,hl⟩ := penalize hp f ht
  obtain ⟨H,ha,hb⟩ := envelope hp f hL
  refine ⟨f,H,L,hf,⟨hL,?_,hb⟩,hl⟩
  intro a ha' b hb'
  simpa only [cost,dist_self,mul_zero,add_zero] using ha (a+b-centroid P) a ha' b hb'

lemma Envelope.three (h : Envelope P f H L) (ht : Penalized P 3 f L) : Finish3 P f H := by
  intro x hx
  obtain ⟨a,ha,b,hb,he⟩ := h.exact_at (refl P x)
  have hh := ht ![a,b,x] (by intro i;fin_cases i <;> assumption)
  rw [Fin.sum_univ_three,Fin.sum_univ_three] at hh
  change 0 ≤ f a+f b+f x + L * ‖a+b+x-(3:ℕ) • centroid P‖ at hh
  have eq : a+b-centroid P-refl P x = a+b+x-(3:ℕ) • centroid P := by
    rw [refl,show (3:ℕ)=2+1 by rfl,succ_nsmul]
    abel
  rw [he,cost,dist_eq_norm,eq]
  linarith only [hh]

lemma residual_pair (a b c d z t g : E) :
    ‖a+b+c+d-(g+g+z+t)‖ ≤ dist (a+b-g) z + dist (c+d-g) t := by
  rw [dist_eq_norm,dist_eq_norm,show a+b+c+d-(g+g+z+t)=(a+b-g-z)+(c+d-g-t) by abel]
  exact norm_add_le _ _

lemma Envelope.add (h : Envelope P f H L) (z t : E)
    (ht : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P,
      0 ≤ f a+f b+f c+f d + L * ‖a+b+c+d-(centroid P+centroid P+z+t)‖) :
    0 ≤ H z + H t := by
  obtain ⟨a,ha,b,hb,he⟩ := h.exact_at z
  obtain ⟨c,hc,d,hd,he'⟩ := h.exact_at t
  have hw := mul_le_mul_of_nonneg_left (residual_pair a b c d z t (centroid P)) h.nonneg
  rw [he,he',cost,cost]
  linarith only [ht a ha b hb c hc d hd,hw]

def oddPart (P : Set E) (H : C(E, ℝ)) : C(E, ℝ) :=
  ⟨fun z => (H z - H (refl P z))/2,by unfold refl; fun_prop⟩

lemma Envelope.four (h : Envelope P f H L) (ht : Penalized P 4 f L) :
    Minor P f (oddPart P H) ∧ Finish4 P (oddPart P H) := by
  have h₀ (z : E) : 0 ≤ H z + H (refl P z) := by
    apply h.add
    intro a ha b hb c hc d hd
    have hh := ht ![a,b,c,d] (by intro i;fin_cases i <;> assumption)
    rw [Fin.sum_univ_four,Fin.sum_univ_four] at hh
    have he : centroid P+centroid P+z+refl P z = (4:ℕ) • centroid P := by
      rw [refl,show (4:ℕ)=2+1+1 by rfl,succ_nsmul,succ_nsmul]
      abel
    rw [he]
    exact hh
  constructor
  · intro x hx y hy
    change (H (x+y-centroid P)-H (refl P (x+y-centroid P)))/2 ≤ _
    linarith only [h₀ (x+y-centroid P),h.minor x hx y hy]
  intro z
  change (H (refl P z)-H (refl P (refl P z)))/2 = -((H z-H (refl P z))/2)
  rw [show refl P (refl P z)=z by unfold refl;abel]
  ring

lemma Envelope.five (h : Envelope P f H L) (ht : Penalized P 5 f L) : Finish5 P f H := by
  intro x hx z
  let t := (3:ℕ) • centroid P - x - z
  obtain ⟨a,ha,b,hb,he⟩ := h.exact_at z
  obtain ⟨c,hc,d,hd,he'⟩ := h.exact_at t
  have hh := ht ![x,a,b,c,d] (by intro i;fin_cases i <;> assumption)
  rw [Fin.sum_univ_succ,Fin.sum_univ_four,Fin.sum_univ_succ,Fin.sum_univ_four] at hh
  change 0 ≤ f x+(f a+f b+f c+f d)+L * ‖x+(a+b+c+d)-(5:ℕ) • centroid P‖ at hh
  have hs : x+(a+b+c+d)-(5:ℕ) • centroid P =
      a+b+c+d-(centroid P+centroid P+z+t) := by
    rw [show (5:ℕ)=3+1+1 by rfl,succ_nsmul,succ_nsmul]
    unfold t
    abel
  rw [hs] at hh
  have hw := mul_le_mul_of_nonneg_left (residual_pair a b c d z t (centroid P)) h.nonneg
  change 0 ≤ f x + H z + H t
  rw [he,he',cost,cost]
  linarith only [hh,hw]

theorem two_site_iff (hp : IsPentagon P) {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 5) :
    ¬ Published P n ↔ TwoSite P n := by
  refine ⟨fun h => ?_,TwoSite.refutes hp⟩
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨f,H,L,hf,hc,ht⟩ := recover hp h
  rcases (show n=3 ∨ n=4 ∨ n=5 by omega) with rfl|rfl|rfl
  · exact ⟨f,H,hf,hc.minor,.inl ⟨rfl,hc.three ht⟩⟩
  · exact ⟨f,oddPart P H,hf,(hc.four ht).1,.inr (.inl ⟨rfl,(hc.four ht).2⟩)⟩
  · exact ⟨f,H,hf,hc.minor,.inr (.inr ⟨rfl,hc.five ht⟩)⟩

theorem all_iff_no_two_site (hp : IsPentagon P) :
    (∀ n : ℕ, 3 ≤ n → Published P n) ↔ ¬ ∃ n, TwoSite P n := by
  constructor
  · rintro h ⟨n,hw⟩
    have hn : 3 ≤ n := by
      obtain ⟨_,_,_,_,he⟩ := hw
      unfold Terminal at he
      rcases he with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
    exact hw.refutes hp (h n hn)
  intro h n hn
  by_contra hf
  obtain ⟨m,h₁,h₂,h₃⟩ := (bad_count P hp).mp ⟨n,hn,hf⟩
  exact h ⟨m,(two_site_iff hp h₁ h₂).mp (fun he => h₃ ((published_iff hp m).mp he))⟩

end PentMix.Replace
