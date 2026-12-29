import MeshDual

/- A finite linear test on dyadic subdivisions of the three fan triangles. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Mesh
open Skip Normalize
variable {z : Par} {m n : ℕ}

instance nonemptyDepth (m : ℕ) : Nonempty (depth m) := by
  induction m with
  | zero => exact ⟨()⟩
  | succ m ih =>
    obtain ⟨i⟩ := ih
    exact ⟨((0:Fin 4),i)⟩

def fan (z : Par) : Fin 3 → Tile :=
  ![⟨va z,vb z,vc z⟩,⟨va z,vc z,vd z⟩,⟨va z,vd z,ve z⟩]

lemma positive (hz : z ∈ strict) (j : Fin 3) : 0 < (fan z j).area := by
  have h := (strict_info hz).1
  unfold Valid at h
  fin_cases j
  · exact h.ccw.abc
  · exact h.ccw.acd
  · exact h.ccw.ade

lemma in_body (hz : z ∈ strict) (j : Fin 3) : (fan z j).inside (body z) := by
  have h := (strict_info hz).1
  unfold Valid at h
  have hc := h.ccw.cycle
  fin_cases j
  · exact ⟨hc.mem,hc.next.mem,hc.next.next.mem⟩
  · exact ⟨hc.mem,hc.next.next.mem,hc.next.next.next.mem⟩
  · exact ⟨hc.mem,hc.next.next.next.mem,hc.next.next.next.next.mem⟩

lemma tiny (hz : z ∈ strict) (i : Fin 5) : ‖node z i‖ ≤ 2 := by
  obtain ⟨h1,h2,h3,h4⟩ := strict_unit hz
  have h (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : ‖xy x y‖ ≤ 2 := by
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_two,Real.sqrt_le_iff]
    change (0:ℝ) ≤ 2 ∧ ‖x‖^2 + ‖y‖^2 ≤ (2:ℝ)^2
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

lemma fan_bound (hz : z ∈ strict) (j : Fin 3) : (fan z j).radius 4 := by
  have h (i j : Fin 5) : dist (node z i) (node z j) ≤ 4 := by
    linarith only [dist_le_norm_add_norm (node z i) (node z j),tiny hz i,tiny hz j]
  fin_cases j
  · exact ⟨h 0 1,h 1 2,h 2 0⟩
  · exact ⟨h 0 2,h 2 3,h 3 0⟩
  · exact ⟨h 0 3,h 3 4,h 4 0⟩

abbrev Label (m : ℕ) := Fin 3 × depth m

def mesh (z : Par) (m : ℕ) (i : Label m) := tileAt (fan z i.1) m i.2
def rep (z : Par) (m : ℕ) (i : Label m) := (mesh z m i).a
def rad (m : ℕ) : ℝ := 4/2^m

lemma mesh_info (hz : z ∈ strict) (i : Label m) :
    (mesh z m i).inside (body z) ∧ (mesh z m i).radius (rad m) :=
  descendants (in_body hz i.1) (isPentagon (strict_info hz).1).2.1 (fan_bound hz i.1) i.2

def total (z : Par) {m : ℕ} (h : Label m → ℝ) :=
  ∑ i : Label m, (fan z i.1).area * h i

lemma mesh_sum (hz : z ∈ strict) (m : ℕ) (f : C(E,ℝ)) :
    total z (fun i : Label m => (mesh z m i).value f) = 4^m * Skip.integral f z := by
  have hs (j : Fin 3) := tile_sum (isPentagon (strict_info hz).1) (in_body hz j)
    (positive hz j) f m
  unfold total mesh
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,hs]
  rw [Fin.sum_univ_three]
  change det (va z) (vb z) (vc z) * (4^m * tri f (va z) (vb z) (vc z)) +
    det (va z) (vc z) (vd z) * (4^m * tri f (va z) (vc z) (vd z)) +
    det (va z) (vd z) (ve z) * (4^m * tri f (va z) (vd z) (ve z)) = _
  unfold Skip.integral
  ring

lemma sum_bound (hz : z ∈ strict) (f : C(E,ℝ)) (h : Label m → ℝ)
    (hu : ∀ i y, dist y (rep z m i) ≤ rad m → f y ≤ h i) :
    4^m * Skip.integral f z ≤ volume.real S * total z h := by
  rw [← mesh_sum hz, total,total,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (positive hz i.1).le
  exact sub_integral _ fun _ hy => hu i _ ((mesh_info hz i).2.mem_ball hy)

def passes (z : Par) (n m : ℕ) :=
  ∀ h : Label m → ℝ, Accept (rep z m) (rad m) n (n • mean z) h → 0 ≤ total z h

lemma real_S_pos (hz : z ∈ strict) : 0 < volume.real S := by
  have hv := (strict_info hz).1
  have ha := real_area_pos hv
  have hc : Cycle (body z) (va z) (vb z) (vc z) (vd z) (ve z) := (Shape.ccw hv).cycle
  rw [hc.area (isPentagon hv)] at ha
  exact pos_of_mul_pos_right ha hc.twice_pos.le

lemma necessary [NeZero n] (hz : z ∈ strict) (hm : Mix (body z) n) (m : ℕ) :
    passes z n m := by
  intro h hh
  have hv := (strict_info hz).1
  rw [mean_eq hv] at hh
  obtain ⟨f,hf,ht⟩ := envelope (by unfold rad; positivity) hh
  have he := Dual.test_of_joint (isPentagon hv) hm f (fun x hx => ht x hx.2)
  rw [uniform_mean hv] at he
  have hu := nonneg_of_mul_nonneg_right he (inv_pos.mpr (real_area_pos hv))
  exact nonneg_of_mul_nonneg_right ((mul_nonneg (by positivity) hu).trans (sum_bound hz f h hf))
    (real_S_pos hz)

end PentMix.Table.Mesh
