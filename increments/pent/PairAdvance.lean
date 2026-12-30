import PairPenalty
import Mathlib.Tactic.Abel

/-! Two three-variable inequalities suffice for all copy counts.
A genuine failure can be pulled back to a failure of one of these inequalities. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Replace

variable {P : Set E} {n k : ℕ}

lemma strict_failure [NeZero n] (hp : IsPentagon P) (hn : ¬ Mix P n) :
    ∃ f : C(E, ℝ), (∫ x, f x ∂uniformOn P) < 0 ∧
      ∀ x ∈ Dual.slice n P (n • centroid P), 0 < ∑ i, f (x i) := by
  have hbad : ¬ Dual.Test n P (n • centroid P) := fun h => hn (Dual.joint_of_test hp h)
  unfold Dual.Test at hbad
  push Not at hbad
  obtain ⟨g,hg,hneg⟩ := hbad
  let δ : ℝ := -(∫ x, g x ∂uniformOn P)/2
  have hδ : 0 < δ := by unfold δ;linarith only [hneg]
  have hu := uniform_probability hp
  refine ⟨g + ContinuousMap.const _ δ,?_,?_⟩
  · simp only [ContinuousMap.add_apply,ContinuousMap.const_apply]
    rw [integral_add (integrable_unif hp g.continuous) (integrable_const _),
      integral_const,probReal_univ,one_smul]
    unfold δ
    linarith only [hneg]
  intro x hx
  simp only [ContinuousMap.add_apply,ContinuousMap.const_apply,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact add_pos_of_nonneg_of_pos (hg x hx) (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hδ)

/-- Replacing coordinate zero by a pair changes the sum by the centroid.
The penalty allows all pairs, so the intermediate dual test is continuous. -/
lemma rest (hp : IsPentagon P) (hs : Mix P (k+1))
    (f H : C(E, ℝ)) (L : ℝ)
    (he : ∀ z, ∃ a ∈ P, ∃ b ∈ P, H z = cost f (centroid P) L (a,b) z)
    (ht : ∀ x : Fin (k+2) → E, (∀ i, x i ∈ P) →
      0 ≤ (∑ i, f (x i)) + L * ‖(∑ i, x i) - (k+2) • centroid P‖) :
    0 ≤ (∫ x, H x ∂uniformOn P) + k * (∫ x, f x ∂uniformOn P) := by
  let F : Dual.Tests (k+1) := Fin.cons H (fun _ => f)
  have hF (t : Dual.slice (k+1) P ((k+1) • centroid P)) :
      0 ≤ ∑ i, F i (t.val i) := by
    let x := t.val
    obtain ⟨a,ha,b,hb,heq⟩ := he (x 0)
    let y : Fin k → E := fun i => x i.succ
    let z : Fin (k+2) → E := Fin.cons a (Fin.cons b y)
    have hz : ∀ i, z i ∈ P := by
      intro i
      refine Fin.cases ha (fun j => ?_) i
      refine Fin.cases hb (fun l => ?_) j
      exact t.property.1 _
    have hg := ht z hz
    have hx : x 0 + (∑ i, y i) = (k+1) • centroid P := by
      have h := t.property.2
      rw [Fin.sum_univ_succ] at h
      exact h
    have hres : (∑ i, z i) - (k+2) • centroid P = a+b-centroid P-x 0 := by
      rw [Fin.sum_univ_succ]
      simp only [z,Fin.cons_zero,Fin.cons_succ]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      rw [succ_nsmul,← hx]
      abel
    rw [hres] at hg
    simp only [z,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at hg
    rw [Fin.sum_univ_succ]
    change 0 ≤ H (x 0) + (∑ i, f (y i))
    rw [heq,cost,dist_eq_norm]
    linarith only [hg]
  have hi (g : C(E, ℝ)) : Integrable g (uniformOn P) := integrable_unif hp g.continuous
  have hh := Dual.family_nonneg hi (Dual.test_of_joint hp hs) F hF
  change 0 ≤ ∑ i, ∫ x, F i x ∂uniformOn P at hh
  rw [Fin.sum_univ_succ] at hh
  simpa only [F,Fin.cons_zero,Fin.cons_succ,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] using hh

theorem step (hp : IsPentagon P) (hc : Bound P (forward P)) (hs : Mix P (k+1)) :
    Mix P (k+2) := by
  by_contra hn
  obtain ⟨f,hf,ht⟩ := strict_failure hp hn
  obtain ⟨L,hL,hpen⟩ := penalize hp f ht
  obtain ⟨H,hle,he⟩ := envelope hp f hL
  have hh := hc f (-H) (by
    intro x hx y hy z _ hxy
    have h := hle z x hx y hy
    have hr : x+y-centroid P=z := sub_eq_of_eq_add hxy
    simp only [cost,hr,dist_self,mul_zero,add_zero] at h
    rw [ContinuousMap.neg_apply]
    simpa only [sub_eq_add_neg] using sub_nonneg.mpr h)
  simp only [ContinuousMap.neg_apply,integral_neg] at hh
  have hz := rest hp hs f H L he hpen
  have hh' := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) k) hf.le
  linarith only [hh,hz,hf,hh']

theorem advance (hp : IsPentagon P) (hc : Law P (forward P))
    (hn : 0 < n) (hs : Published P n) : Published P (n+1) := by
  cases n with
  | zero => omega
  | succ k =>
    exact (published_iff hp _).mpr (step hp (hc.bound hp) ((published_iff hp _).mp hs))

theorem all_of_triples (hp : IsPentagon P) (hback : Law P (back P)) (hfwd : Law P (forward P)) :
    ∀ n : ℕ, 3 ≤ n → Published P n := by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact (back_iff hp).mp hback
  | succ k hk ih => exact advance hp hfwd (by omega) ih

theorem all_of_bounds (hp : IsPentagon P) (hback : Bound P (back P)) (hfwd : Bound P (forward P)) :
    ∀ n : ℕ, 3 ≤ n → Published P n :=
  all_of_triples hp (hback.law hp (continuous_const.sub continuous_id))
    (hfwd.law hp (continuous_id.add continuous_const))

theorem reduces (h : ∀ P, IsPentagon P → Bound P (back P) ∧ Bound P (forward P)) :
    AllPentagons := by
  intro P n hb hv hn
  have hp : IsPentagon P := ⟨hb.1,hb.2.1,hb.2.2,hv⟩
  exact all_of_bounds hp (h P hp).1 (h P hp).2 n hn

theorem residual (hp : IsPentagon P) :
    (∃ n : ℕ, 3 ≤ n ∧ ¬ Published P n) ↔
      ¬ Published P 3 ∨ (¬ Bound P (forward P) ∧ (¬ Published P 4 ∨ ¬ Published P 5)) := by
  constructor
  · intro hf
    by_cases h₃ : Published P 3
    · have hfwd : ¬ Bound P (forward P) := by
        intro h
        obtain ⟨n,hn,he⟩ := hf
        exact he (all_of_bounds hp (((back_iff hp).mpr h₃).bound hp) h n hn)
      obtain ⟨n,hn,hn',hfail⟩ := (bad_count P hp).mp hf
      have he : ¬ Published P n := fun hh => hfail ((published_iff hp n).mp hh)
      by_cases h₄ : n = 4
      · exact .inr ⟨hfwd,.inl (h₄ ▸ he)⟩
      by_cases h₅ : n = 5
      · exact .inr ⟨hfwd,.inr (h₅ ▸ he)⟩
      exact False.elim (he ((show n = 3 by omega).symm ▸ h₃))
    exact .inl h₃
  · rintro (he|⟨_,he|he⟩)
    · exact ⟨3,le_rfl,he⟩
    · exact ⟨4,by decide,he⟩
    · exact ⟨5,by decide,he⟩

end PentMix.Replace
