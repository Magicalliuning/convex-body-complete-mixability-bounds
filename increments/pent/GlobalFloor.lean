import PairAdvance
import PentagonCriterion

/-! A separator which stays valid under every change of the supporting polygon.
Recentering occurs on the argument of the test. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Vary
open PentMix.Replace

variable {P : Set E} {n : ℕ}

def Global (n : ℕ) (F : C(E, ℝ)) : Prop :=
  ∀ x : Fin n → E, ∑ i, x i = 0 → 0 ≤ ∑ i, F (x i)

def recenter (F : C(E, ℝ)) (g : E) : C(E, ℝ) :=
  ⟨fun x => F (x-g),F.continuous.comp (continuous_id.sub continuous_const)⟩

def value (P : Set E) (F : C(E, ℝ)) := ∫ x, F (x-centroid P) ∂uniformOn P

structure Witness (P : Set E) (n : ℕ) (F : C(E, ℝ)) : Prop where
  valid : Global n F
  negative : value P F < 0
  growth : ∃ C : ℝ, ∀ x, ‖x‖-C ≤ F x
  lip : ∃ L : ℝ, 0 < L ∧ ∀ x y, |F x-F y| ≤ L * dist x y

lemma shift_sum (x : Fin n → E) (g : E) :
    ∑ i, (x i - g) = ∑ i, x i - n • g := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]

theorem Global.nonneg [NeZero n] (hp : IsPentagon P) {F : C(E, ℝ)} (hf : Global n F)
    (hm : Published P n) : 0 ≤ value P F := by
  apply Dual.test_of_joint hp ((published_iff hp n).mp hm) (recenter F (centroid P))
  intro x hx
  exact hf (fun i => x i-centroid P) (by rw [shift_sum,hx.2,sub_self])

lemma lower_extension (hp : IsPentagon P) (f : C(E, ℝ)) (K : ℝ) (hk : 1 ≤ K) :
    ∃ F : C(E, ℝ), (∀ x ∈ P, F (x-centroid P) ≤ f x) ∧
      (∀ y, ∃ a ∈ P, F y = f a + K*dist (a-centroid P) y) ∧
      (∃ C : ℝ, ∀ y, ‖y‖-C ≤ F y) ∧ (∀ y z, |F y-F z| ≤ K*dist y z) := by
  let g := centroid P
  let c := fun x y => f x + K*dist (x-g) y
  have hn : P.Nonempty := ⟨g,Pair.centroid_mem hp⟩
  have ht (y) : Continuous (fun x => c x y) :=
    f.continuous.add (continuous_const.mul ((continuous_id.sub continuous_const).dist continuous_const))
  choose a ha hmin using fun y => hp.1.exists_isMinOn hn (ht y).continuousOn
  let F := fun y => c (a y) y
  have hk' : 0 < K := by linarith
  have hl (x y : E) : F x - F y ≤ K*dist x y := by
    have h₀ : F x ≤ c (a y) x := hmin x (ha y)
    have h₁ := mul_le_mul_of_nonneg_left (dist_triangle (a y - g) y x) hk'.le
    rw [dist_comm y x] at h₁
    unfold F c at h₀ ⊢
    linarith only [h₀,h₁]
  have hLip (x y : E) : |F x-F y| ≤ K*dist x y := by
    have h := hl y x
    rw [dist_comm y x] at h
    exact abs_le.mpr ⟨by linarith only [h],hl x y⟩
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    refine Metric.continuousAt_iff.mpr fun ε he => ⟨ε/K,by positivity,?_⟩
    intro y hy
    rw [Real.dist_eq]
    exact (hLip y x).trans_lt ((lt_div_iff₀' hk').mp hy)
  refine ⟨⟨F,hc⟩,?_,fun y => ⟨a y,ha y,rfl⟩,?_,hLip⟩
  · intro x hx
    refine (hmin (x-g) hx).trans ?_
    simp [c]
  have hk₁ : Continuous (fun x => ‖x-g‖ - f x) :=
    (continuous_id.sub continuous_const).norm.sub f.continuous
  obtain ⟨u,_,hu⟩ := hp.1.exists_isMaxOn hn hk₁.continuousOn
  refine ⟨‖u-g‖ - f u,fun y => ?_⟩
  have hm : ‖a y-g‖ - f (a y) ≤ ‖u-g‖ - f u := hu (ha y)
  have h := dist_triangle (0:E) (a y-g) y
  rw [dist_zero_left,dist_zero_left] at h
  change ‖y‖ - _ ≤ f (a y) + K*dist (a y-g) y
  linarith only [hm,h,le_mul_of_one_le_left (show 0 ≤ dist (a y-g) y from dist_nonneg) hk]

theorem global_iff [NeZero n] (hp : IsPentagon P) :
    ¬ Published P n ↔ ∃ F : C(E, ℝ), Witness P n F := by
  constructor
  · intro hn
    obtain ⟨f,hf,ht⟩ := strict_failure hp (fun h => hn ((published_iff hp n).mpr h))
    obtain ⟨L,hL,hpen⟩ := penalize hp f ht
    obtain ⟨F,hsub,he,hg,hlip⟩ := lower_extension hp f (L+1) (by linarith)
    refine ⟨F,?_,?_,hg,L+1,by linarith,hlip⟩
    · intro x hx
      choose a ha hmin using fun i => he (x i)
      have h := dist_sum_sum_le Finset.univ (fun i => a i-centroid P) x
      rw [shift_sum,hx,dist_zero_right] at h
      have h₀ := mul_le_mul (show L ≤ L+1 by linarith) h (norm_nonneg _) (by linarith)
      simp_rw [hmin]
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      exact (hpen a ha).trans (add_le_add le_rfl h₀)
    · have hc : Continuous (fun x => F (x-centroid P)) := (recenter F (centroid P)).continuous
      exact lt_of_le_of_lt (integral_mono_ae (integrable_unif hp hc)
        (integrable_unif hp f.continuous) ((Pair.uniform_ae hp).mono hsub)) hf
  rintro ⟨F,hF⟩ hm
  exact hF.negative.not_ge (hF.valid.nonneg hp hm)

end PentMix.Table.Vary
