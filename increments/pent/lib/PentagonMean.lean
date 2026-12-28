import PentagonCriterion

/-! Shoelace-type centroid formula from the fan decomposition. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table
variable {P : Set E} {a b c d e : E}

def coord (i : Fin 2) : C(E,ℝ) := ⟨fun x => x i, PiLp.continuous_apply _ _ _⟩

lemma tri_cyclic (f : C(E,ℝ)) (h : 0 < det a b c) :
    tri f b c a = tri f a b c := by
  have he : cell b c a = cell a b c := by
    ext x
    rw [cell_pos (show 0 < det b c a by rwa [det_next]), cell_pos h]
    tauto
  apply mul_left_cancel₀ (abs_ne_zero.mpr h.ne')
  conv_lhs => rw [← det_next a b c]
  rw [← integral_cell,he,integral_cell]

lemma tri_coordinate (i : Fin 2) (h : 0 < det a b c) :
    3 * tri (coord i) a b c = volume.real S * (a i + b i + c i) := by
  have hj (p q r : E) :
      Integrable (fun u => coord i (pt p q r u)) (volume.restrict S) :=
    ((map_continuous (coord i)).comp (cont_pt p q r)).continuousOn.integrableOn_compact compact_S
  have hk : Integrable (fun u => coord i (pt a b c u) + coord i (pt b c a u))
      (volume.restrict S) := (hj a b c).add (hj b c a)
  have ht : 3 * tri (coord i) a b c =
      tri (coord i) a b c + tri (coord i) b c a + tri (coord i) c a b := by
    rw [tri_cyclic (coord i) (show 0 < det b c a by rwa [det_next]),
      tri_cyclic (coord i) h]
    ring
  have hs (u : E) : coord i (pt a b c u) + coord i (pt b c a u) + coord i (pt c a b u) =
      a i + b i + c i := by
    simp only [coord, ContinuousMap.coe_mk, pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [ht]
  unfold tri
  rw [← integral_add (hj a b c) (hj b c a), ← integral_add hk (hj c a b)]
  simp only [hs, integral_const,measureReal_restrict_apply_univ,smul_eq_mul]

def twice (a b c d e : E) : ℝ := det a b c + det a c d + det a d e

lemma Cycle.twice_pos (h : Cycle P a b c d e) : 0 < twice a b c d e :=
  add_pos (add_pos h.abc h.acd) h.ade

lemma Cycle.area (h : Cycle P a b c d e) (hp : IsPentagon P) :
    volume.real P = twice a b c d e * volume.real S := by
  have hc := h.integral_fan hp (ContinuousMap.const E (1 : ℝ))
  simp only [tri,ContinuousMap.const_apply,integral_const,measureReal_restrict_apply_univ,
    smul_eq_mul,mul_one] at hc
  rw [hc,twice]
  ring

lemma mean_coord (hp : IsPentagon P) (i : Fin 2) :
    volume.real P * (centroid P) i = ∫ x in P, coord i x := by
  have hi : Integrable (fun x : E => x) (uniformOn P) := integrable_unif hp continuous_id
  have h : (centroid P) i = ∫ x, coord i x ∂uniformOn P :=
    ((EuclideanSpace.proj i).integral_comp_comm hi).symm
  have hv : 0 < (volume P).toReal := ENNReal.toReal_pos (area_pos hp).ne' hp.1.measure_lt_top.ne
  rw [h,uniformOn,integral_smul_measure,smul_eq_mul,measureReal_def,ENNReal.toReal_inv,
    mul_inv_cancel_left₀ hv.ne']

theorem Cycle.mean (h : Cycle P a b c d e) (hp : IsPentagon P) (i : Fin 2) :
    twice a b c d e * (3 * (centroid P) i) =
      det a b c * (a i + b i + c i) + det a c d * (a i + c i + d i) +
      det a d e * (a i + d i + e i) := by
  have hv : 0 < volume.real P := ENNReal.toReal_pos (area_pos hp).ne' hp.1.measure_lt_top.ne
  rw [h.area hp] at hv
  have hs : 0 < volume.real S := pos_of_mul_pos_right hv h.twice_pos.le
  have he := mean_coord hp i
  rw [h.area hp,h.integral_fan hp] at he
  apply mul_left_cancel₀ hs.ne'
  linarith only [congrArg (fun r => det a b c * r) (tri_coordinate i h.abc),
    congrArg (fun r => det a c d * r) (tri_coordinate i h.acd),
    congrArg (fun r => det a d e * r) (tri_coordinate i h.ade),he]

/-- Canonical coordinates on the diagonals bd and ce. -/
def blend (p q : E) (t : ℝ) : E := t • p + (1-t) • q

def fanLeft (a b c d e : E) := blend b d (det a b c / twice a b c d e)
def fanRight (a b c d e : E) := blend e c (det a d e / twice a b c d e)

theorem Cycle.fan_sum (h : Cycle P a b c d e) (hp : IsPentagon P) :
    a + fanLeft a b c d e + fanRight a b c d e = (3:ℕ) • centroid P := by
  ext i
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  simp only [fanLeft,fanRight,blend,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  have ht := h.twice_pos
  field_simp
  have h' := h.mean hp i
  unfold twice at h' ⊢
  linarith only [h']

lemma blend_mem {p q : E} {t : ℝ} (hp : Convex ℝ P) (h : p ∈ P) (k : q ∈ P)
    (ht : t ∈ Icc (0:ℝ) 1) : blend p q t ∈ P :=
  hp h k ht.1 (sub_nonneg.mpr ht.2) (by ring)

theorem Cycle.fan_tuple (h : Cycle P a b c d e) (hp : IsPentagon P) :
    ![a,fanLeft a b c d e,fanRight a b c d e] ∈ Dual.slice 3 P (3 • centroid P) := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · exact h.mem
    · apply blend_mem hp.2.1 h.next.mem h.next.next.next.mem
      exact ⟨(div_pos h.abc h.twice_pos).le, (div_le_one h.twice_pos).mpr
        (by unfold twice; linarith only [h.acd,h.ade])⟩
    · apply blend_mem hp.2.1 h.next.next.next.next.mem h.next.next.mem
      exact ⟨(div_pos h.ade h.twice_pos).le, (div_le_one h.twice_pos).mpr
        (by unfold twice; linarith only [h.abc,h.acd])⟩
  · rw [Fin.sum_univ_three]
    exact h.fan_sum hp

end PentMix.Table
