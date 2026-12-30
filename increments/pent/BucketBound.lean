import DyadicWitness

/-! Tighten the tile radius to leave space for a lattice rounding step. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Mesh
open Skip Normalize
variable {z : Par} {m n : ℕ}

lemma small_node (hz : z ∈ strict) (i : Fin 5) : ‖node z i‖ ≤ 3/2 := by
  obtain ⟨h1,h2,h3,h4⟩ := strict_unit hz
  have h (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : ‖xy x y‖ ≤ 3/2 := by
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_two,Real.sqrt_le_iff]
    change (0:ℝ) ≤ 3/2 ∧ ‖x‖^2 + ‖y‖^2 ≤ (3/2:ℝ)^2
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    refine ⟨by norm_num,?_⟩
    linarith only [pow_le_pow_left₀ (abs_nonneg _) hx 2,pow_le_pow_left₀ (abs_nonneg _) hy 2]
  fin_cases i
  · exact h 0 0 (by norm_num) (by norm_num)
  · exact h z.1 (-z.2.2.1) (by rw [abs_of_pos h1.1];exact h1.2.le)
      (by rw [abs_neg,abs_of_pos h3.1];exact h3.2.le)
  · exact h 1 0 (by norm_num) (by norm_num)
  · exact h 0 1 (by norm_num) (by norm_num)
  · exact h (-z.2.2.2) z.2.1 (by rw [abs_neg,abs_of_pos h4.1];exact h4.2.le)
      (by rw [abs_of_pos h2.1];exact h2.2.le)

lemma small_fan (hz : z ∈ strict) (j : Fin 3) : (fan z j).radius 3 := by
  have h (i j : Fin 5) : dist (node z i) (node z j) ≤ 3 := by
    linarith only [dist_le_norm_add_norm (node z i) (node z j),small_node hz i,small_node hz j]
  fin_cases j
  · exact ⟨h 0 1,h 1 2,h 2 0⟩
  · exact ⟨h 0 2,h 2 3,h 3 0⟩
  · exact ⟨h 0 3,h 3 4,h 4 0⟩

lemma small_mesh (hz : z ∈ strict) (i : Label m) :
    (mesh z m i).radius (3/2^m) :=
  (descendants (in_body hz i.1) (isPentagon (strict_info hz).1).2.1 (small_fan hz i.1) i.2).2

lemma small_sum_bound (hz : z ∈ strict) (f : C(E,ℝ)) (h : Label m → ℝ)
    (hu : ∀ i y, dist y (rep z m i) ≤ 3/2^m → f y ≤ h i) :
    4^m * Skip.integral f z ≤ volume.real S * total z h := by
  rw [← mesh_sum hz, total,total,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (positive hz i.1).le
  exact sub_integral _ fun _ hy => hu i _ ((small_mesh hz i).mem_ball hy)

lemma small_necessary [NeZero n] (hz : z ∈ strict) (hm : Mix (body z) n) (m : ℕ) :
    ∀ h : Label m → ℝ, Accept (rep z m) (3/2^m) n (n • mean z) h → 0 ≤ total z h := by
  intro h hh
  have hv := (strict_info hz).1
  rw [mean_eq hv] at hh
  obtain ⟨f,hf,ht⟩ := envelope (by positivity) hh
  have he := Dual.test_of_joint (isPentagon hv) hm f (fun x hx => ht x hx.2)
  rw [uniform_mean hv] at he
  have hu := nonneg_of_mul_nonneg_right he (inv_pos.mpr (real_area_pos hv))
  exact nonneg_of_mul_nonneg_right ((mul_nonneg (by positivity) hu).trans (small_sum_bound hz f h hf))
    (real_S_pos hz)

end PentMix.Table.Mesh
