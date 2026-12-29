import MeshInteger

/- One finite alphabet of integers suffices throughout an open patch
of counterexamples, simultaneously at all sufficiently deep levels. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace PentMix.Table.Mesh
open Skip

variable {z : Par} {n B m : ℕ} {f : C(E,ℝ)}

def SmallWitness (z : Par) (n m B : ℕ) :=
  ∃ w : Label m → ℤ, (∀ i, |w i| ≤ (B:ℤ)) ∧
  total z (fun i => (w i:ℝ)) < 0 ∧
  ∀ j : Fin n → Label m,
    closeEnough (∑ i, rep z m (j i)) (n • mean z) (2*n*rad m) →
      0 ≤ ∑ i, (w (j i):ℝ)

lemma SmallWitness.mono {B' : ℕ} (h : SmallWitness z n m B) (hb : B ≤ B') :
    SmallWitness z n m B' := by
  obtain ⟨w,hw,hh⟩ := h
  exact ⟨w,fun i => (hw i).trans (by exact_mod_cast hb),hh⟩

theorem SmallWitness.refutes [NeZero n] (hz : z ∈ strict) (h : SmallWitness z n m B) :
    IsPentagon (body z) ∧ ¬ Published (body z) n := by
  obtain ⟨w,_,hn,ht⟩ := h
  have hp := isPentagon (strict_info hz).1
  refine ⟨hp,fun hm => hn.not_ge (necessary hz ((published_iff hp _).mp hm) m _ ?_)⟩
  intro j hj
  have hr := rad_pos m
  exact ht j ((arithmetic_dist _ _ (by positivity)).mp hj)

lemma ceil_bounded (t : ℝ) (f : C(E,ℝ)) :
    ∃ B : ℕ, ∀ x ∈ Metric.closedBall (0:E) 2, |⌈t*f x⌉| ≤ (B:ℤ) := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:E) 2).exists_bound_of_continuousOn
    (show Continuous (fun x => t*f x) from continuous_const.mul (map_continuous f)).continuousOn
  obtain ⟨B,hB⟩ := exists_nat_gt (K+1)
  refine ⟨B,?_⟩
  intro x hx
  have he := hK x hx
  rw [Real.norm_eq_abs] at he
  have hu : |(⌈t*f x⌉:ℝ)| ≤ (B:ℝ) := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp he,hB,Int.le_ceil (t*f x),Int.ceil_lt_add_one (t*f x)]
  exact_mod_cast hu

theorem height_patch (hz : z ∈ excludes n f) :
    ∃ U : Set Par, IsOpen U ∧ z ∈ U ∧ U ⊆ strict ∧
      ∃ B M : ℕ, ∀ m : ℕ, M ≤ m → ∀ w ∈ U, SmallWitness w n m B := by
  obtain ⟨δ,hδ,hs⟩ := slack hz
  obtain ⟨ε,hε,hu⟩ := margin hz
  let U := (strict ∩ Metric.ball z δ) ∩ {w | 0 < Skip.integral (offset f ε) w}
  have ho : IsOpen U := (isOpen_strict.inter Metric.isOpen_ball).inter
    (isOpen_lt continuous_const (cont_integral _))
  let t := 2/ε
  have ht : 0 < t := by unfold t; positivity
  have he : t*ε = 2 := div_mul_cancel₀ _ hε.ne'
  obtain ⟨B,hB⟩ := ceil_bounded t f
  obtain ⟨η,hη,hf⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:E) 6).uniformContinuousOn_of_continuous
      (map_continuous f).continuousOn) (ε/2) (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (rad_zero.eventually (gt_mem_nhds (lt_min hδ hη)))
  refine ⟨U,ho,⟨⟨hz.1,Metric.mem_ball_self hδ⟩,hu⟩,fun _ h => h.1.1,B,M,?_⟩
  intro m hm w hw
  have hg := hw.1.1
  have hb := bounded hg
  have hk : rad m < min δ η := hM m hm
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hk
  have hv := hs w hw.1.2 (rad m) (by rw [abs_of_pos (rad_pos _)];exact h₁)
  let a (i : Label m) := ⌈t * f (rep w m i)⌉
  have hrep (i : Label m) : rep w m i ∈ Metric.closedBall (0:E) 2 := hb (mesh_info hg i).1.1
  refine ⟨a,fun i => hB _ (hrep i),?_,?_⟩
  · let H := fun i => -(a i:ℝ)/t
    have hpos : 0 < total w H := by
      apply pos_of_mul_pos_right _ (real_S_pos hg).le
      refine lt_of_lt_of_le (mul_pos (show (0:ℝ)<4^m by positivity) hw.2) (sum_bound hg _ _ ?_)
      intro i y hy
      have hx : dist (rep w m i) (0:E) ≤ 2 := hrep i
      have h₃ : rep w m i ∈ Metric.closedBall (0:E) 6 := hx.trans (by norm_num)
      have h₄ : y ∈ Metric.closedBall (0:E) 6 := by
        have hrd : rad m ≤ 4 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
        rw [Metric.mem_closedBall]
        linarith only [hx,hy,hrd,dist_triangle y (rep w m i) 0]
      have he' := hf (rep w m i) h₃ y h₄ (by rw [dist_comm];exact hy.trans_lt h₂)
      rw [Real.dist_eq] at he'
      change -(f y + ε) ≤ -(⌈t*f (rep w m i)⌉:ℝ)/t
      rw [le_div_iff₀ ht]
      linarith only [he,mul_lt_mul_of_pos_left (abs_lt.mp he').2 ht,
        Int.ceil_lt_add_one (t*f (rep w m i))]
    have hid : t * total w H = -total w (fun i => (a i:ℝ)) := by
      unfold total H
      rw [Finset.mul_sum,← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      field_simp
    exact neg_pos.mp (hid ▸ mul_pos ht hpos)
  intro j hj
  have hr := rad_pos m
  have hsum := accept_sample hg hv j ((arithmetic_dist _ _ (by positivity)).mpr hj)
  have hu' := mul_nonneg ht.le hsum
  rw [Finset.mul_sum] at hu'
  exact hu'.trans (Finset.sum_le_sum fun i _ => Int.le_ceil _)

end PentMix.Table.Mesh
