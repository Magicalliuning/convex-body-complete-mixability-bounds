import MeshFan

/- A single dual violation rejects all sufficiently fine finite tests
throughout one nonempty open set of parameters. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace PentMix.Table.Mesh
open Skip
variable {z : Par} {n m : ℕ} {f : C(E,ℝ)}

def relaxed (n : ℕ) (f : C(E,ℝ)) : Set (Par × ℝ) :=
  {v | ∃ u : Fin n → Weight,
    dist (∑ i, pick v.1 (u i)) (n • mean v.1) ≤ 2*n*v.2 ∧ ∑ i, f (pick v.1 (u i)) ≤ 0}

lemma closed_relaxed (n : ℕ) (f : C(E,ℝ)) : IsClosed (relaxed n f) := by
  let V := (Par × ℝ) × (Fin n → Weight)
  let F (i : Fin n) (v : V) := pick v.1.1 (v.2 i)
  have hc (i : Fin n) : Continuous (F i) :=
    cont_pick (continuous_fst.comp continuous_fst) ((continuous_apply i).comp continuous_snd)
  let B : Set V := {v | dist (∑ i, F i v) (n • mean v.1.1) ≤ 2*n*v.1.2} ∩
    {v | ∑ i, f (F i v) ≤ 0}
  have hb : IsClosed B := by
    apply IsClosed.inter
    · exact isClosed_le ((continuous_finsetSum _ fun i _ => hc i).dist
        ((cont_mean.comp (continuous_fst.comp continuous_fst)).const_smul n))
        (continuous_const.mul (continuous_snd.comp continuous_fst))
    · exact isClosed_le (continuous_finsetSum _ fun i _ => (map_continuous f).comp (hc i))
        continuous_const
  have he : relaxed n f = Prod.fst '' B := by
    ext p
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨(p,u),hu,rfl⟩
    · rintro ⟨⟨p,u⟩,h,rfl⟩
      exact ⟨u,h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace B hb

lemma slack (hz : z ∈ excludes n f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Par, dist w z < δ → ∀ t : ℝ, |t| < δ → (w,t) ∉ relaxed n f := by
  have ho : (z,(0:ℝ)) ∉ relaxed n f := by
    rintro ⟨u,he,hf⟩
    simp only [mul_zero,dist_le_zero] at he
    exact hz.2.2 ⟨u,he,hf⟩
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp (closed_relaxed n f).isOpen_compl _ ho
  refine ⟨δ,hδ,fun w hw t ht => hsub ?_⟩
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  exact ⟨hw,by simpa only [Real.dist_eq,sub_zero] using ht⟩

lemma accept_sample (hz : z ∈ strict) (hr : (z,rad m) ∉ relaxed n f) :
    Accept (rep z m) (rad m) n (n • mean z) (fun i => f (rep z m i)) := by
  intro j hj
  have hm (i : Fin n) : ∃ u : Weight, pick z u = rep z m (j i) := by
    change rep z m (j i) ∈ range (pick z)
    rw [range_pick]
    exact (mesh_info hz (j i)).1.1
  choose u hu using hm
  by_contra! hn
  apply hr
  refine ⟨u,?_⟩
  simp only [hu]
  exact ⟨hj,hn.le⟩

lemma bounded (hz : z ∈ strict) : body z ⊆ Metric.closedBall (0:E) 2 := by
  have hc : body z = convexHull ℝ (range (node z)) := by rw [range_node];rfl
  rw [hc]
  refine convexHull_min ?_ (convex_closedBall _ _)
  rintro _ ⟨j,rfl⟩
  simpa only [Metric.mem_closedBall,dist_zero_right] using tiny hz j

def offset (f : C(E,ℝ)) (ε : ℝ) : C(E,ℝ) := -(f + ContinuousMap.const E ε)

lemma margin (hz : z ∈ excludes n f) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < Skip.integral (offset f ε) z := by
  have hv := (strict_info hz.1).1
  have hp := isPentagon hv
  have hh : (∫ x, f x ∂uniformOn (body z)) < 0 := by
    rw [uniform_mean hv]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (real_area_pos hv)) hz.2.1
  let ε := -(∫ x, f x ∂uniformOn (body z))/2
  refine ⟨ε,by unfold ε; linarith,?_⟩
  have _ := uniform_probability hp
  have ho : 0 < ∫ x, offset f ε x ∂uniformOn (body z) := by
    simp only [offset,ContinuousMap.neg_apply,ContinuousMap.add_apply,ContinuousMap.const_apply]
    rw [integral_neg,integral_add (integrable_unif hp (map_continuous f)) (integrable_const _),
      integral_const,probReal_univ,one_smul]
    unfold ε
    linarith only [hh]
  rw [uniform_mean hv] at ho
  exact pos_of_mul_pos_right ho (inv_pos.mpr (real_area_pos hv)).le

lemma rad_pos (m : ℕ) : 0 < rad m := by unfold rad; positivity

lemma rad_zero : Tendsto rad atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_div_atTop _

theorem uniform_reject (hz : z ∈ excludes n f) :
    ∃ U : Set Par, IsOpen U ∧ z ∈ U ∧ U ⊆ strict ∧
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ w ∈ U, ¬ passes w n m := by
  obtain ⟨δ,hδ,hs⟩ := slack hz
  obtain ⟨ε,hε,hu⟩ := margin hz
  let U := (strict ∩ Metric.ball z δ) ∩ {w | 0 < Skip.integral (offset f ε) w}
  have ho : IsOpen U := (isOpen_strict.inter Metric.isOpen_ball).inter
    (isOpen_lt continuous_const (cont_integral _))
  refine ⟨U,ho,⟨⟨hz.1,Metric.mem_ball_self hδ⟩,hu⟩,fun _ h => h.1.1,?_⟩
  obtain ⟨η,hη,hf⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:E) 6).uniformContinuousOn_of_continuous
      (map_continuous f).continuousOn) ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.1 (rad_zero.eventually (gt_mem_nhds (lt_min hδ hη)))
  refine ⟨M,?_⟩
  intro m hm w hw ht
  have hg := hw.1.1
  have hb := bounded hg
  have hk : rad m < min δ η := hM m hm
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hk
  have hv := hs w hw.1.2 (rad m) (by rw [abs_of_pos (rad_pos _)];exact h₁)
  have hp := ht _ (accept_sample hg hv)
  let H := fun i : Label m => -f (rep w m i)
  have hn : total w H ≤ 0 := by
    unfold H total
    simp only [mul_neg,Finset.sum_neg_distrib]
    exact neg_nonpos.mpr hp
  have he : 4^m * Skip.integral (offset f ε) w ≤ volume.real S * total w H := by
    apply sum_bound hg
    intro i y hy
    have hx : dist (rep w m i) (0:E) ≤ 2 := hb (mesh_info hg i).1.1
    have hrep : rep w m i ∈ Metric.closedBall (0:E) 6 := hx.trans (by norm_num)
    have hpt : y ∈ Metric.closedBall (0:E) 6 := by
      have hrd : rad m ≤ 4 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
      rw [Metric.mem_closedBall]
      linarith only [hx,hy,hrd,dist_triangle y (rep w m i) 0]
    have he' := hf (rep w m i) hrep y hpt (by rw [dist_comm];exact hy.trans_lt h₂)
    rw [Real.dist_eq] at he'
    change -(f y + ε) ≤ -f (rep w m i)
    linarith only [(abs_lt.mp he').2]
  exact (not_lt_of_ge (he.trans (mul_nonpos_of_nonneg_of_nonpos (real_S_pos hg).le hn)))
    (mul_pos (by positivity) hw.2)

end PentMix.Table.Mesh
