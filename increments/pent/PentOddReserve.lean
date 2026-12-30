import PentReserve
import PentSymmetricTest

/-! A centrally symmetric reflection region permits three copies as well as pairs. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Reserve
open Pair Slide

variable {P : Set E} {f : E → ℝ} {A : Finset E} {M : ℝ} {n i j k r : ℕ}
  {a b c s : E}

lemma triple_integral (hp : IsPentagon P) (s : E) (F : E → ℝ) (hf : Continuous F)
    (ht : ∀ x ∈ lens P s, ∀ y ∈ lens P s, ∀ z ∈ lens P s,
      x+y+z = s + (1/2:ℝ) • s → 0 ≤ F x + F y + F z) :
    0 ≤ ∫ x in lens P s, F x := by
  let o := (1/2:ℝ) • s
  have ho : o + o = s := by
    unfold o
    rw [← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  let K := (fun x : E => o+x) ⁻¹' lens P s
  have e : K = (fun x => -o+x) '' lens P s := by
    ext x
    constructor
    · intro hx
      exact ⟨o+x,hx,by abel⟩
    · rintro ⟨x,hx,rfl⟩
      change o + (-o+x) ∈ lens P s
      rwa [show o + (-o+x) = x by abel]
  have hc : IsCompact K := by
    rw [e]
    exact (lens_compact hp.1 s).image (continuous_const.add continuous_id)
  have hv : Convex ℝ K := by
    rw [e]
    exact (lens_convex hp.2.1 s).translate (-o)
  have hs : ∀ x, x ∈ K ↔ -x ∈ K := by
    intro x
    change (o+x ∈ P ∧ s-(o+x) ∈ P) ↔ (o+ -x ∈ P ∧ s-(o+ -x) ∈ P)
    rw [show s-(o+x)=o+ -x by rw [← ho]; abel,
      show s-(o+ -x)=o+x by rw [← ho]; abel,and_comm]
  have h := (measurePreserving_add_left volume o).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft o).measurableEmbedding F (lens P s)
  change (∫ x in K, F (o+x)) = ∫ x in lens P s, F x at h
  rw [← h]
  rcases K.eq_empty_or_nonempty with h₀ | hn
  · simp [h₀]
  refine SymmetricTest.compact_test hc hv hn hs
    ⟨fun x => F (o+x), hf.comp (continuous_const.add continuous_id)⟩ ?_
  intro x hx y hy z hz hxyz
  apply ht (o+x) hx (o+y) hy (o+z) hz
  change o+x+(o+y)+(o+z) = s+o
  rw [← ho]
  calc
    _ = o+o+o+(x+y+z) := by abel
    _ = _ := by rw [hxyz,add_zero]

lemma odd_cost (h : Gap P n A f M) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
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

theorem odd_bound (h : Gap P n A f M) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hn : i+j+k+3+r+r=n)
    (he : i • a + j • b + k • c + (s + (1/2:ℝ) • s) + r • s = n • centroid P) :
    (n:ℝ) * volume.real (lens P s) < (3 + 2 * (r:ℝ)) * volume.real P := by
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
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) ht,
    mul_le_mul_of_nonneg_left hu (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hr.le),
    mul_lt_mul_of_pos_left h.small hr]

end PentMix.Table.Reserve
