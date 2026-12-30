import NineDeficit
import PentNineBudget

/-! Area inequalities with the constant 35/4 in place of the copy count.
This specializes the earlier argument for odd and even reserve sizes. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Nine
open Pair Slide
open Reserve (Packet copies append_packet triple_integral)
variable {P : Set E} {f : E → ℝ} {A : Finset E} {M : ℝ} {n i j k r : ℕ}
  {a b c s : E}
lemma pair_cost (h : Deficit P n A f M) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hn : i+j+k+r+r=n)
    (he : i • a + j • b + k • c + r • s = n • centroid P)
    (x : E) (hx : x ∈ lens P s) : M ≤ (r:ℝ) * (f x + f (s-x)) := by
  have p := append_packet (append_packet (append_packet (append_packet (copies f (h.pts.inside ha) i)
    (copies f (h.pts.inside hb) j)) (copies f (h.pts.inside hc) k))
    (copies f hx.1 r)) (copies f (show s-x ∈ P from hx.2) r)
  have e : i • a + j • b + k • c + r • x + r • (s-x) = n • centroid P := by
    rw [add_assoc, ← smul_add, show x + (s-x) = s by abel, he]
  rw [hn,e] at p
  obtain ⟨u,hu,hs,hcost⟩ := p
  have H := h.test u ⟨hu,hs⟩
  rw [hcost,(h.vanish _ ha).self_of_nhds,(h.vanish _ hb).self_of_nhds,
    (h.vanish _ hc).self_of_nhds] at H
  simpa only [mul_zero,zero_add,mul_add] using H

theorem repeat_bound (h : Deficit P n A f M) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hr : 0 < r) (hn : i+j+k+r+r=n)
    (he : i • a + j • b + k • c + r • s = n • centroid P) :
    (35/4:ℝ) * volume.real (lens P s) < 2 * (r:ℝ) * volume.real P := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have sub : lens P s ⊆ P := inter_subset_left
  have hi : IntegrableOn f P volume := h.cont.continuousOn.integrableOn_compact h.hp.1
  have hf : IntegrableOn f (lens P s) volume := hi.mono_set sub
  have hj : IntegrableOn (fun x => f (s-x)) (lens P s) volume :=
    ((h.cont.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      h.hp.1).mono_set sub
  have ht : IntegrableOn (fun _ => M / r) (lens P s) volume :=
    integrableOn_const (finite_part h.hp sub)
  have hbnd := setIntegral_mono_on ht (hf.add hj) (Pair.measurable h.hp.1.measurableSet s)
    (fun x hx => (div_le_iff₀' hr').mpr (pair_cost h ha hb hc hn he x hx))
  change (∫ _ in lens P s, M / r) ≤ ∫ x in lens P s, f x + f (s-x) at hbnd
  rw [setIntegral_const,smul_eq_mul,integral_add hf hj,refl_int,← two_mul,
    ← mul_div_assoc,div_le_iff₀ hr'] at hbnd
  have hu : (∫ x in lens P s, f x) ≤ ∫ x in P, f x :=
    setIntegral_mono_set hi (Filter.Eventually.of_forall h.nn)
      (Filter.Eventually.of_forall (fun _ hx => hx.1))
  apply lt_of_mul_lt_mul_left _ h.pos.le
  linarith only [mul_le_mul_of_nonneg_left hbnd (show (0:ℝ) ≤ 35/4 by norm_num),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ (35/4:ℝ) * r by positivity),
    mul_lt_mul_of_pos_left h.small hr']

lemma odd_cost (h : Deficit P n A f M) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hn : i+j+k+3+r+r=n)
    (he : i • a + j • b + k • c + (s + (1/2:ℝ) • s) + r • s = n • centroid P)
    {x y z : E} (hx : x ∈ lens P s) (hy : y ∈ lens P s) (hz : z ∈ lens P s)
    (hxyz : x+y+z=s + (1/2:ℝ) • s) (p : E) (hp : p ∈ lens P s) :
    M ≤ f x + f y + f z + (r:ℝ)*(f p + f (s-p)) := by
  have pre := append_packet (append_packet (copies f (h.pts.inside ha) i)
    (copies f (h.pts.inside hb) j)) (copies f (h.pts.inside hc) k)
  have tr := append_packet (append_packet (copies f hx.1 1) (copies f hy.1 1)) (copies f hz.1 1)
  have pa := append_packet (copies f hp.1 r) (copies f (show s-p ∈ P from hp.2) r)
  have hpa := append_packet (append_packet pre tr) pa
  have hn' : i+j+k+(1+1+1)+(r+r) = n := by omega
  have hs : i • a + j • b + k • c + ((1:ℕ) • x + (1:ℕ) • y + (1:ℕ) • z)
      + (r • p + r • (s-p)) = n • centroid P := by
    rw [one_smul,one_smul,one_smul,hxyz,← smul_add,show p+(s-p)=s by abel,he]
  rw [hn',hs] at hpa
  obtain ⟨u,hu,hu',hcost⟩ := hpa
  have hh := h.test u ⟨hu,hu'⟩
  rw [hcost,(h.vanish _ ha).self_of_nhds,(h.vanish _ hb).self_of_nhds,
    (h.vanish _ hc).self_of_nhds] at hh
  simpa only [Nat.cast_one,one_mul,mul_zero,zero_add,mul_add] using hh

theorem odd_bound (h : Deficit P n A f M) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hn : i+j+k+3+r+r=n)
    (he : i • a + j • b + k • c + (s + (1/2:ℝ) • s) + r • s = n • centroid P) :
    (35/4:ℝ) * volume.real (lens P s) < (3 + 2 * (r:ℝ)) * volume.real P := by
  let F : E → ℝ := fun x => (3+(r:ℝ))*f x + r*f (s-x) - M
  have hcF : Continuous F := ((continuous_const.mul h.cont).add
    (continuous_const.mul (h.cont.comp (continuous_const.sub continuous_id)))).sub continuous_const
  have ht : 0 ≤ ∫ x in lens P s, F x := by
    apply triple_integral h.hp s F hcF
    intro x hx y hy z hz hxyz
    have H := odd_cost h ha hb hc hn he hx hy hz hxyz
    unfold F
    linarith only [H x hx,H y hy,H z hz]
  have sub : lens P s ⊆ P := inter_subset_left
  have hi : IntegrableOn f P volume := h.cont.continuousOn.integrableOn_compact h.hp.1
  have hf : IntegrableOn f (lens P s) volume := hi.mono_set sub
  have hj : IntegrableOn (fun x => f (s-x)) (lens P s) volume :=
    ((h.cont.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      h.hp.1).mono_set sub
  have hM : IntegrableOn (fun _ => M) (lens P s) volume :=
    integrableOn_const (finite_part h.hp sub)
  have h₁ := hf.const_mul (3+(r:ℝ))
  have h₂ := hj.const_mul (r:ℝ)
  have hsum : IntegrableOn (fun x => (3+(r:ℝ))*f x + r*f (s-x)) (lens P s) volume :=
    h₁.add h₂
  unfold F at ht
  rw [integral_sub hsum hM,integral_add h₁ h₂,
    integral_const_mul,integral_const_mul,refl_int,setIntegral_const,smul_eq_mul] at ht
  have hu : (∫ x in lens P s, f x) ≤ ∫ x in P, f x :=
    setIntegral_mono_set hi (Filter.Eventually.of_forall h.nn)
      (Filter.Eventually.of_forall (fun _ hx => hx.1))
  have hr : 0 < 3 + 2 * (r:ℝ) := by positivity
  apply lt_of_mul_lt_mul_left _ h.pos.le
  linarith only [mul_nonneg (show (0:ℝ) ≤ 35/4 by norm_num) ht,
    mul_le_mul_of_nonneg_left hu (mul_nonneg (show (0:ℝ) ≤ 35/4 by norm_num) hr.le),
    mul_lt_mul_of_pos_left h.small hr]

theorem cost_bound (h : Deficit P n A f M) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hr : 2 ≤ r) (hn : i+j+k+r=n)
    (he : i • a + j • b + k • c + ((r:ℝ)/2) • s = n • centroid P) :
    (35/4:ℝ) * volume.real (lens P s) < (r:ℝ) * volume.real P := by
  rcases (show (∃ l : ℕ, 0 < l ∧ r=l+l) ∨ (∃ l : ℕ, r=3+l+l) from by
      by_cases h₀ : r%2=0
      · exact .inl ⟨r/2,by omega,by omega⟩
      · exact .inr ⟨(r-3)/2,by omega⟩) with ⟨l,hl,h₁⟩ | ⟨l,h₁⟩
  · have hl' : (r:ℝ) = 2*l := by rw [h₁]; push_cast; ring
    have e : ((r:ℝ)/2) • s = l • s := by
      rw [hl',show 2 * (l:ℝ) / 2 = l by ring,Nat.cast_smul_eq_nsmul]
    rw [e] at he
    rw [hl']
    exact repeat_bound h ha hb hc (i:=i) (j:=j) (k:=k) (s:=s) hl (by omega) he
  · have hl' : (r:ℝ) = 3+2*l := by rw [h₁]; push_cast; ring
    have e : ((r:ℝ)/2) • s = (s+(1/2:ℝ) • s) + l • s := by
      rw [hl',← Nat.cast_smul_eq_nsmul ℝ]
      ext z
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    rw [e,← add_assoc] at he
    rw [hl']
    exact odd_bound h ha hb hc (r:=l) (i:=i) (j:=j) (k:=k) (s:=s) (by omega) he

lemma Deficit.scarce (h : Deficit P n A f M) : Scarce P n A :=
  ⟨h.hp,h.pts,fun _ ha _ hb _ hc _ _ _ _ hr _ hn _ he => cost_bound h ha hb hc hr hn he⟩

end PentMix.Table.Nine
