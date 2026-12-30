import LinearImages

/-! Minimize the raw integral on the linear images of a single centered
pentagon. A singular image has zero score. This step does not use any
theorem on polygons with fewer vertices. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace PentMix.Table.Vary

variable {p : Corners} {n : ℕ} {L : End2} {F : C(E,ℝ)} {d : ℝ}

def firstHalf := {q : Corners | 0 ≤ det (q 0) (q 1) (q 2)}

lemma firstHalf_closed : IsClosed firstHalf := by
  apply isClosed_le continuous_const
  unfold det
  fun_prop

lemma jac_pos_of_negative (ho : ordered p) (h : atList p L ∈ firstHalf)
    (hneg : score F (atList p L) < 0) : 0 < jac L := by
  change 0 ≤ det (L (p 0)) (L (p 1)) (L (p 2)) at h
  rw [image_det] at h
  refine (nonneg_of_mul_nonneg_left h ho.abc).lt_of_ne (fun he => ?_)
  rw [image_score,← he,zero_mul] at hneg
  exact lt_irrefl _ hneg

def OrbitMin (p : Corners) (F : C(E,ℝ)) (L : End2) : Prop :=
  0 < jac L ∧ score F (atList p L) < 0 ∧
    ∀ M : End2, 0 < jac M → score F (atList p L) ≤ score F (atList p M)

lemma orbit_any (ho : ordered p) (hz : center p = 0)
    (hg : ∃ R : ℝ, ∀ x, ‖x‖-R ≤ F x) (hn : score F p < 0) : ∃ L, OrbitMin p F L := by
  obtain ⟨hp,hc⟩ := valid_body ho
  obtain ⟨R,hR⟩ := hg
  let K : Set Corners := {q | ∀ i, q i ∈ Metric.closedBall (0:E) (9*R)}
  let A : Set Corners := (atList p).range
  have ha : IsClosed A := (atList p).range.closed_of_finiteDimensional
  have hk : IsCompact K := isCompact_pi_infinite (fun _ : Fin 5 => isCompact_closedBall _ _)
  have he : adjusted p = p := by
    funext i
    rw [adjusted,shiftBy,Rim.mean_eq hp hc,← center_eq hp hc,hz,sub_zero]
  have hmem : p ∈ family := ⟨p,ho,he⟩
  have hs : p ∈ (K ∩ A) ∩ firstHalf :=
    ⟨⟨bounded_negative hR hmem hn,LinearMap.id,rfl⟩,ho.abc.le⟩
  obtain ⟨q,hq,hmin⟩ := ((hk.inter_right ha).inter_right firstHalf_closed).exists_isMinOn
    ⟨_,hs⟩ (cont_score F).continuousOn
  have hneg : score F q < 0 := (hmin hs).trans_lt hn
  obtain ⟨⟨_,L,rfl⟩,hf⟩ := hq
  refine ⟨L,jac_pos_of_negative ho hf hneg,hneg,?_⟩
  intro M hM
  rcases le_or_gt 0 (score F (atList p M)) with h'|h'
  · exact hneg.le.trans h'
  exact hmin ⟨⟨bounded_negative hR (centered_image ho hz hM) h',M,rfl⟩,
    (image_order ho hM).abc.le⟩

lemma orbit_minimum (ho : ordered p) (hz : center p = 0)
    (h : Witness (polygon p) n F) : ∃ L, OrbitMin p F L := by
  obtain ⟨hp,hc⟩ := valid_body ho
  have he : adjusted p = p := by
    funext i
    rw [adjusted,shiftBy,Rim.mean_eq hp hc,← center_eq hp hc,hz,sub_zero]
  have hn : score F p < 0 := by
    have hu := (sign_iff hp).mp h.negative
    rwa [← score_eq hp hc,he] at hu
  exact orbit_any ho hz h.growth hn

lemma OrbitMin.stationary (h : OrbitMin p F L) (ho : ordered p) (M : End2) :
    speed (pull L F) p (atList p M) = 0 := by
  let v := atList p M
  apply two_sided_zero (f:=flux (pull L F) p v)
    (path_cont (w:=fun _ => v) (flux_cont _ _) continuousAt_const)
  filter_upwards [nearby ho (move_cont p v) (move_zero p v)] with t ht
  have hj : 0 < jac (LinearMap.id + t • M) := by
    apply jac_pos_of_order ho
    rw [image_move]
    exact ht
  have he := h.2.2 (L.comp (LinearMap.id + t • M)) (by rw [jac_comp];exact mul_pos h.1 hj)
  change score F (atList p L) ≤ score F (atList (move p v t) L) at he
  rw [image_score,image_score,score_move] at he
  have hu := le_of_mul_le_mul_left he h.1
  linarith only [hu]

structure OrbitPrice (n : ℕ) (p : Corners) (F : C(E,ℝ)) (d : ℝ) : Prop where
  positive : 0 < d
  margin : Margin n F d
  negative : score F p < 0
  fixed : ∀ M : End2, speed F p (atList p M) = 0

theorem orbit_failure [NeZero n] (ho : ordered p) (hz : center p = 0)
    (hn : ¬ Published (polygon p) n) : ∃ F d, OrbitPrice n p F d := by
  have hp := (valid_body ho).1
  obtain ⟨f,hf⟩ := (global_iff hp).mp hn
  obtain ⟨d,hd,hw,hm⟩ := hf.raise hp
  obtain ⟨L,hL⟩ := orbit_minimum ho hz hw
  refine ⟨_,d,hd,hm.pull L,?_,hL.stationary ho⟩
  have he := hL.2.1
  rw [image_score] at he
  exact neg_of_mul_neg_right he hL.1.le

end PentMix.Table.Vary
