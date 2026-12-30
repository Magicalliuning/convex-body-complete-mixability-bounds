import StationaryEdges

/-! A fixed positive price gap on every zero-sum tuple survives minimization,
including the linear correction for the moving centroid. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Vary

variable {P : Set E} {n : ℕ} {p q : Corners} {F : C(E,ℝ)} {d : ℝ}

def Margin (n : ℕ) (F : C(E,ℝ)) (d : ℝ) : Prop :=
  ∀ x : Fin n → E, ∑ i, x i = 0 → (n:ℝ)*d ≤ ∑ i, F (x i)

lemma Margin.correct (h : Margin n F d) (a b : ℝ) : Margin n (corrected F a b) d := by
  intro x hx
  have he (i : Fin 2) : ∑ j, coord i (x j) = 0 := by
    change ∑ j, (EuclideanSpace.proj i : E →L[ℝ] ℝ) (x j) = 0
    rw [← map_sum,hx,map_zero]
  simp only [corrected_eval,Finset.sum_sub_distrib,← Finset.mul_sum,he,mul_zero,sub_zero]
  exact h x hx

def liftPrice (F : C(E,ℝ)) (d : ℝ) : C(E,ℝ) := F + ContinuousMap.const E d

lemma lift_apply (F : C(E,ℝ)) (d : ℝ) (x : E) : liftPrice F d x = F x + d := rfl

lemma lift_value (hp : IsPentagon P) (F : C(E,ℝ)) (d : ℝ) :
    value P (liftPrice F d) = value P F + d := by
  let _ := uniform_probability hp
  have hi : Integrable (fun x => F (x-centroid P)) (uniformOn P) :=
    integrable_unif hp (recenter F (centroid P)).continuous
  simp only [value,lift_apply]
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]

theorem Witness.raise (h : Witness P n F) (hp : IsPentagon P) :
    ∃ d : ℝ, 0 < d ∧ Witness P n (liftPrice F d) ∧ Margin n (liftPrice F d) d := by
  let d := -value P F / 2
  have hd : 0 < d := by unfold d; linarith only [h.negative]
  have hm : Margin n (liftPrice F d) d := by
    intro x hx
    simp only [lift_apply,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    exact le_add_of_nonneg_left (h.valid x hx)
  refine ⟨d,hd,⟨fun x hx => le_trans (mul_nonneg (Nat.cast_nonneg n) hd.le) (hm x hx),
    ?_,?_,?_⟩,hm⟩
  · rw [lift_value hp]
    unfold d
    linarith only [h.negative]
  · obtain ⟨M,hM⟩ := h.growth
    exact ⟨M,fun x => (hM x).trans (le_add_of_nonneg_right hd.le)⟩
  · obtain ⟨L,hL,hf⟩ := h.lip
    refine ⟨L,hL,fun x y => ?_⟩
    rw [lift_apply,lift_apply,add_sub_add_right_eq_sub]
    exact hf x y

lemma score_calibrated (hp : p ∈ closure family) (q : Corners) (F : C(E,ℝ)) :
    score (calibrated q F) p = score F p := by
  rw [calibrated,corrected_score,centered_moment hp 0,centered_moment hp 1,
    mul_zero,mul_zero,sub_zero,sub_zero]

def LeastScore (F : C(E,ℝ)) (p : Corners) : Prop :=
  ∀ q ∈ closure family, score F p ≤ score F q

lemma Worst.least_corrected (h : Worst n F p) : LeastScore (calibrated p F) p := by
  intro q hq
  rw [score_calibrated h.limit,score_calibrated hq]
  exact h.least q hq

theorem strong_minimum [NeZero n] (hp : IsPentagon P) (hn : ¬ Published P n) :
    ∃ (p : Corners) (F : C(E,ℝ)) (d : ℝ),
      Critical n F p ∧ LeastScore F p ∧ 0 < d ∧ Margin n F d := by
  obtain ⟨f,hf⟩ := (global_iff hp).mp hn
  obtain ⟨d,hd,hw,hm⟩ := hf.raise hp
  obtain ⟨p,hp'⟩ := extremum hp hw
  exact ⟨p,_,d,hp'.critical,hp'.least_corrected,hd,hm.correct _ _⟩

end PentMix.Table.Vary
