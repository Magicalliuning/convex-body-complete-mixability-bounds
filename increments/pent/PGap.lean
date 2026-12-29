import PContact

/- Simultaneously normalize all tuple inequalities using one affine
function. Compare Wang.gap_of_failure in the author's convex-body work. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace PentMix.Pair

variable {P : Set E} {n k : ℕ} {A : Finset E} {f : E → ℝ} {M : ℝ}

structure Gap (P : Set E) (n : ℕ) (A : Finset E) (f : E → ℝ) (M : ℝ) : Prop where
  hp : IsPentagon P
  pts : Contacts P A
  cont : Continuous f
  nn : ∀ y, 0 ≤ f y
  vanish : ∀ y ∈ A, ∀ᶠ x in 𝓝 y, f x = 0
  pos : 0 < M
  small : (n:ℝ) * (∫ y in P, f y) < M * volume.real P
  test : ∀ x ∈ Dual.slice n P (n • centroid P), M ≤ ∑ i, f (x i)

theorem gap [NeZero n] (hp : IsPentagon P) (hfail : ¬ Mix P n) :
    ∃ A f M, Gap P n A f M := by
  have hneg : ¬ Dual.Test n P (n • centroid P) := fun h => hfail (Dual.joint_of_test hp h)
  unfold Dual.Test at hneg
  push Not at hneg
  obtain ⟨h,ht,hn⟩ := hneg
  let δ := -(∫ x, h x ∂uniformOn P)/2
  have hd : 0 < δ := by unfold δ;linarith
  obtain ⟨A,hA,hsmall⟩ := small hp (map_continuous h)
  obtain ⟨L,b,hu,hv⟩ := hsmall δ hd
  let u := fun x => h x + L x - b
  let f := fun x => max (u x - δ) 0
  let M := (n:ℝ) * (L (centroid P) - b - δ)
  have hu' : Continuous u := ((map_continuous h).add L.continuous).sub continuous_const
  have hf : Continuous f := (hu'.sub continuous_const).max continuous_const
  have hz (x) : 0 ≤ f x := le_max_right _ _
  have hμ := uniform_probability hp
  have hi := integrable_unif hp (map_continuous h)
  have hj : Integrable (fun x : E => x) (uniformOn P) := integrable_unif hp continuous_id
  have hu₀ : Integrable (fun x => L x) (uniformOn P) := L.integrable_comp hj
  have hmid : (∫ x, f x ∂uniformOn P) ≤ ∫ x, u x ∂uniformOn P :=
    integral_mono_ae (integrable_unif hp hf) (integrable_unif hp hu')
      ((uniform_ae hp).mono fun x hx => max_le (sub_le_self _ hd.le) (hu _ hx))
  have he : (∫ x, u x ∂uniformOn P) = (∫ x, h x ∂uniformOn P)+L (centroid P)-b := by
    unfold u centroid
    have hsum : Integrable (fun x => h x + L x) (uniformOn P) := hi.add hu₀
    rw [integral_sub hsum (integrable_const _),integral_add hi hu₀,integral_const,
      probReal_univ,one_smul,L.integral_comp_comm hj]
  have hb : (n:ℝ)*(∫ x, f x ∂uniformOn P) < M := by
    apply mul_lt_mul_of_pos_left _ (Nat.cast_pos.mpr (NeZero.pos n))
    unfold δ
    linarith only [hn,he,hmid]
  have hn₀ : 0 < M := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg hz)) hb
  refine ⟨A,f,M,hp,hA,hf,hz,?_,hn₀,?_,?_⟩
  · intro a ha
    have h' : ∀ᶠ x in 𝓝 a, u x < δ := hu'.continuousAt.eventually_lt continuousAt_const (hv a ha)
    exact h'.mono fun x hx => max_eq_right (sub_nonpos.mpr hx.le)
  · rw [uniformOn,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
      ← Measure.real_def,← mul_assoc,mul_comm (n:ℝ),mul_assoc,← div_eq_inv_mul] at hb
    exact (div_lt_iff₀ (ENNReal.toReal_pos (area_pos hp).ne' hp.1.measure_lt_top.ne)).mp hb
  intro x hx
  have hL : ∑ i, L (x i) = (n:ℝ) * L (centroid P) := by
    rw [← map_sum,hx.2,map_nsmul,nsmul_eq_mul]
  have h₁ : ∑ i, (h (x i) + L (x i) - b - δ) ≤ ∑ i, f (x i) :=
    Finset.sum_le_sum (fun i _ => le_max_left _ _)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,hL,Finset.sum_const,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at h₁
  unfold M
  linarith only [h₁,ht x hx]

def sumFor (P : Set E) (p : Fin k → E) := (k+2) • centroid P - ∑ i, p i

lemma Gap.pair (h : Gap P (k+2) A f M) {p : Fin k → E}
    (hp : ∀ i, p i ∈ P ∧ f (p i)=0) (x : E) (hx : x ∈ P) (hy : sumFor P p-x ∈ P) :
    M ≤ f x + f (sumFor P p-x) := by
  let y := sumFor P p-x
  have hm : Fin.append p ![x,y] ∈ Dual.slice (k+2) P ((k+2) • centroid P) := by
    constructor
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left];exact (hp j).1
      rw [Fin.append_right]
      fin_cases j
      · exact hx
      exact hy
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    unfold y sumFor
    abel
  have he := h.test _ hm
  rw [Fin.sum_univ_add] at he
  simp only [Fin.append_left,Fin.append_right,fun i => (hp i).2,Finset.sum_const_zero,
    zero_add,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at he
  exact he

end PentMix.Pair
