import NineDual
import PentOddReserve

/-! Affine normalization with a lower bound on the marginal measure.
The support and integral comparison follow the author's FreeVertices argument. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace PentMix.Table.Eight
open Pair
open PentMix.Table.Nine (Pass on_support)

variable {P : Set E} {n k : ℕ} {A : Finset E} {f : E → ℝ} {M : ℝ}

structure Deficit (P : Set E) (n : ℕ) (A : Finset E) (f : E → ℝ) (M : ℝ) : Prop where
  hp : IsPentagon P
  pts : Contacts P A
  cont : Continuous f
  nn : ∀ y, 0 ≤ f y
  vanish : ∀ y ∈ A, ∀ᶠ x in 𝓝 y, f x = 0
  pos : 0 < M
  small : (8:ℝ) * (∫ y in P, f y) < M * volume.real P
  test : ∀ x ∈ Dual.slice n P (n • centroid P), M ≤ ∑ i, f (x i)

theorem deficit [NeZero n] {ν : Measure E} [IsProbabilityMeasure ν]
    (hp : IsPentagon P) (hs : ∀ᵐ x ∂ν, x ∈ P) (hc : (∫ x, x ∂ν) = centroid P)
    (hdom : ENNReal.ofReal (8 / (n:ℝ)) • uniformOn P ≤ ν)
    (hneg : ¬ Pass ν n P (n • centroid P)) :
    ∃ A f M, Deficit P n A f M := by
  unfold Pass at hneg
  push Not at hneg
  obtain ⟨h,ht,hn⟩ := hneg
  let δ := -(∫ x, h x ∂ν)/2
  have hd : 0 < δ := by unfold δ;linarith
  obtain ⟨A,hA,hsmall⟩ := small hp (map_continuous h)
  obtain ⟨L,b,hu,hv⟩ := hsmall δ hd
  let u := fun x => h x + L x - b
  let f := fun x => max (u x - δ) 0
  let M := (n:ℝ) * (L (centroid P) - b - δ)
  have hu' : Continuous u := ((map_continuous h).add L.continuous).sub continuous_const
  have hf : Continuous f := (hu'.sub continuous_const).max continuous_const
  have hz (x) : 0 ≤ f x := le_max_right _ _
  have hi := on_support hp hs (map_continuous h)
  have hj : Integrable (fun x : E => x) ν := on_support hp hs continuous_id
  have hu₀ : Integrable (fun x => L x) ν := L.integrable_comp hj
  have hmid : (∫ x, f x ∂ν) ≤ ∫ x, u x ∂ν :=
    integral_mono_ae (on_support hp hs hf) (on_support hp hs hu')
      (hs.mono fun x hx => max_le (sub_le_self _ hd.le) (hu _ hx))
  have he : (∫ x, u x ∂ν) = (∫ x, h x ∂ν)+L (centroid P)-b := by
    unfold u
    have hsum : Integrable (fun x => h x + L x) ν := hi.add hu₀
    rw [integral_sub hsum (integrable_const _),integral_add hi hu₀,integral_const,
      probReal_univ,one_smul,L.integral_comp_comm hj,hc]
  have hb : (n:ℝ)*(∫ x, f x ∂ν) < M := by
    apply mul_lt_mul_of_pos_left _ (Nat.cast_pos.mpr (NeZero.pos n))
    unfold δ
    linarith only [hn,he,hmid]
  have hn₀ : 0 < M := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg hz)) hb
  refine ⟨A,f,M,hp,hA,hf,hz,?_,hn₀,?_,?_⟩
  · intro a ha
    have h' : ∀ᶠ x in 𝓝 a, u x < δ := hu'.continuousAt.eventually_lt continuousAt_const (hv a ha)
    exact h'.mono fun x hx => max_eq_right (sub_nonpos.mpr hx.le)
  · have ht := integral_mono_measure hdom (Eventually.of_forall hz) (on_support hp hs hf)
    have hn' := (Nat.cast_pos (α:=ℝ)).mpr (NeZero.pos n)
    rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by positivity)] at ht
    have hvol : (8:ℝ)*(∫ x, f x ∂uniformOn P) < M := by
      have hh := (mul_le_mul_of_nonneg_left ht hn'.le).trans_lt hb
      rw [← mul_assoc,show (n:ℝ) * (8 / n) = 8 by field_simp] at hh
      exact hh
    rw [uniformOn,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
      ← Measure.real_def,← mul_assoc,mul_comm (8:ℝ),mul_assoc,← div_eq_inv_mul] at hvol
    exact (div_lt_iff₀ (ENNReal.toReal_pos (area_pos hp).ne' hp.1.measure_lt_top.ne)).mp hvol
  intro x hx
  have hL : ∑ i, L (x i) = (n:ℝ) * L (centroid P) := by
    rw [← map_sum,hx.2,map_nsmul,nsmul_eq_mul]
  have h₁ : ∑ i, (h (x i) + L (x i) - b - δ) ≤ ∑ i, f (x i) :=
    Finset.sum_le_sum (fun i _ => le_max_left _ _)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,hL,Finset.sum_const,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at h₁
  unfold M
  linarith only [h₁,ht x hx]

end PentMix.Table.Eight
