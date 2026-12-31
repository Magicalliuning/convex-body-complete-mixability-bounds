import JoinRows

/- Integrating the height tilt gives a known affine density with respect to
the actual volume measure. Summing over the missing vertex cancels it
pointwise, separately for each test. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

open OMA.S_finance_convex_body_complete_mixability
open ConeRows
variable {d : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (E d))

variable {k : ℕ}

def tiltedFun (k : ℕ) (j : Fin (d+1)) (f : Test d) (x : E d) :=
  tilt d k (coords b x j) * f x

lemma tiltedFun_cont (k : ℕ) (j : Fin (d+1)) (f : Test d) :
    Continuous (tiltedFun b k j f) :=
  ((tilt_cont d k).comp ((continuous_apply j).comp (cont_coords b))).mul f.continuous

lemma tiltedFun_int (k : ℕ) (j : Fin (d+1)) (f : Test d) :
    Integrable (tiltedFun b k j f) (volumeLaw b) := by
  have := uniformOn_probability (simplex_body b)
  have hi := (tiltedFun_cont b k j f).continuousOn.integrableOn_compact (simplex_body b).1
    (μ := volumeLaw b)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (uniformOn_ae (simplex_body b).1)] at hi

lemma tilted_integral (hd : 2 ≤ d) (k : ℕ) (j : Fin (d+1)) (f : Test d) :
    tiltedMean b k j f = ∫ x, tiltedFun b k j f x ∂volumeLaw b := by
  rw [row_integral b (simple_law hd) (show 0 < d by omega) j
    (tiltedFun_cont b k j f).measurable (tiltedFun_int b k j f)]
  apply integral_congr_ae
  filter_upwards [beta_ae d] with s hs
  change tilt d k s * (∫ z, f (row b j s z) ∂simple d) = _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(simple_law hd).support] with z hz
  have he : coords b (row b j s z) j = s := by
    rw [row, coords_point b (insert_mem j (Ioo_subset_Icc_self hs) hz).2, insert_same]
  simp only [tiltedFun, he]

lemma tilt_sum (k : ℕ) (x : E d) :
    (∑ j, tilt d k (coords b x j)) = ((d+1:ℕ):ℝ) := by
  have he : (∑ j, coords b x j) = 1 := b.sum_coord_apply_eq_one x
  simp only [tilt,Finset.sum_add_distrib,← Finset.mul_sum, Finset.sum_sub_distrib, he,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,mul_one,
    sub_self,mul_zero,add_zero]

lemma volume_sum (hd : 2 ≤ d) (k : ℕ) (f : Test d) :
    (∑ j, tiltedMean b k j f) = ((d+1:ℕ):ℝ) * ∫ x, f x ∂volumeLaw b := by
  simp only [tilted_integral b hd]
  rw [← integral_finsetSum _ (fun j _ => tiltedFun_int b k j f), ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [tiltedFun, ← Finset.sum_mul, tilt_sum]

lemma boundary_sum (hd : 2 ≤ d) (hb : ∑ j, b j = 0) (f : Test d) :
    (∑ j, rowMean b j f 0) = ((d+1:ℕ):ℝ) * ∫ x, f x ∂coneLaw b := by
  rw [cone_average b (show 0 < d by omega) hb (simple_law hd),
    mul_inv_cancel_left₀ (by positivity : ((d+1:ℕ):ℝ) ≠ 0)]
  rfl

lemma joint_bound (hd : 2 ≤ d) (hk : d ≤ k) (hb : ∑ j, b j = 0)
    (f : Fin (k+1) → Test d) {B : ℝ}
    (h : ∀ x ∈ fixedSum (k+1) (body b) 0, B ≤ ∑ i, f i (x i)) :
    B ≤ (∫ x, f 0 x ∂coneLaw b) + ∑ i : Fin k, ∫ x, f i.succ x ∂volumeLaw b := by
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun j _ => test_vertex b hd hk hb j f h)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib, boundary_sum b hd hb, Finset.sum_comm] at ht
  simp only [volume_sum b hd, ← Finset.mul_sum, ← mul_add] at ht
  exact le_of_mul_le_mul_left ht (by positivity)

def marginals (k : ℕ) : Fin (k+1) → Measure (E d) :=
  Fin.cons (α := fun _ => Measure (E d)) (coneLaw b) (fun _ => volumeLaw b)

lemma marginal_zero (k : ℕ) : marginals b k 0 = coneLaw b := Fin.cons_zero _ _
lemma marginal_succ (i : Fin k) : marginals b k i.succ = volumeLaw b := Fin.cons_succ _ _ _

theorem simplex_partners (hd : 2 ≤ d) (hk : d ≤ k) (hb : ∑ j, b j = 0) :
    Partners k (body b) (volumeLaw b) (coneLaw b) := by
  have hp (i : Fin (k+1)) : IsProbabilityMeasure (marginals b k i) := by
    cases i using Fin.cases with
    | zero => rw [marginal_zero]; exact cone_prob b hb
    | succ i => rw [marginal_succ]; exact uniformOn_probability (simplex_body b)
  have h0 : 0 ∈ body b := mem_of_mem_nhds (body_nhds b hb)
  have hn : (fixedSum (k+1) (body b) 0).Nonempty := ⟨0,fun _ => h0,by simp⟩
  have hc := fixedSum_compact (n := k+1) (simplex_body b).1 0
  have htest (f : Fin (k+1) → Test d) :
      ∃ x ∈ fixedSum (k+1) (body b) 0,
        ∑ i, f i (x i) ≤ ∑ i, ∫ y, f i y ∂marginals b k i := by
    let F := fun (x : Fin (k+1) → E d) => ∑ i, f i (x i)
    have hF : Continuous F := continuous_finsetSum _ fun i _ =>
      (f i).continuous.comp (continuous_apply i)
    obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn hn hF.continuousOn
    refine ⟨x,hx,?_⟩
    rw [Fin.sum_univ_succ (fun i => ∫ y, f i y ∂marginals b k i)]
    simp only [marginal_zero, marginal_succ]
    exact joint_bound b hd hk hb f (fun _ hy => hm hy)
  obtain ⟨π,hπ,hs,hmap⟩ := JointMoment.joint hc (marginals b k) htest
  exact ⟨π,hπ,hs,(hmap 0).trans (marginal_zero b k), fun i =>
    (hmap i.succ).trans (marginal_succ b i)⟩

end SimplexCone
