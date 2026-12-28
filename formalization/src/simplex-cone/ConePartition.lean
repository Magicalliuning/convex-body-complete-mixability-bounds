import SimplexVolume
import SimplexSlice
import RankVolume

/- Replacing one vertex by the centroid covers the simplex by equal-volume
cones. The proof uses a measure inequality and equality of total masses. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

open OMA.S_finance_convex_body_complete_mixability
open ConeRows
variable {d : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (E d))

lemma coord_zero (hb : ∑ j, b j = 0) (i : Fin (d+1)) :
    b.coord i 0 = ((d+1:ℕ):ℝ)⁻¹ := by
  let z : Vec (d+1) := fun _ => ((d+1:ℕ):ℝ)⁻¹
  have hn : ((d+1:ℕ):ℝ) ≠ 0 := by positivity
  have hz : ∑ j, z j = 1 := by
    simp only [z, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn]
  have hp : point b z = 0 := by simp [point, z, ← Finset.smul_sum, hb]
  have he := congrFun (coords_point b hz) i
  rw [hp] at he
  exact he

lemma lin_vertex (hb : ∑ j, b j = 0) (i j : Fin (d+1)) :
    (b.coord i).linear (b j) = (if i = j then 1 else 0) - ((d+1:ℕ):ℝ)⁻¹ := by
  rw [← coord_zero b hb i]
  exact eq_sub_of_add_eq ((split_coord b (b j) i).symm.trans (b.coord_apply i j))

def sector (j : Fin (d+1)) (x : E d) := x - coords b x j • b j

lemma sector_cont (j : Fin (d+1)) : Continuous (sector b j) :=
  continuous_id.sub (((continuous_apply j).comp (cont_coords b)).smul continuous_const)

lemma sector_cover (hb : ∑ j, b j = 0) :
    body b ⊆ ⋃ j, sector b j '' body b := by
  intro x hx
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (coords b x) Finset.univ_nonempty
  let t := ((d+1:ℕ):ℝ) * coords b x j
  have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) ((coords_mem b hx).1 j)
  have hn : ((d+1:ℕ):ℝ) ≠ 0 := by positivity
  let y := x + t • b j
  have eq (i) : coords b y i = coords b x i - coords b x j + (if i = j then t else 0) := by
    unfold y
    rw [split_coord, split_coord b x, map_add, map_smul, smul_eq_mul, lin_vertex b hb,
      mul_sub, show t * ((d+1:ℕ):ℝ)⁻¹ = coords b x j by
        unfold t; field_simp]
    split <;> ring
  refine mem_iUnion.mpr ⟨j, y, ?_, ?_⟩
  · rw [body, b.convexHull_eq_nonneg_coord]
    change ∀ i, 0 ≤ coords b y i
    intro i
    rw [eq]
    exact add_nonneg (sub_nonneg.mpr (hj i (Finset.mem_univ i))) (by split <;> positivity)
  · rw [sector, eq, sub_self, zero_add, if_pos rfl]
    exact add_sub_cancel_right _ _

lemma sector_vol (hb : ∑ j, b j = 0) (j : Fin (d+1)) (S : Set (E d)) :
    volume (sector b j '' S) = ((d+1:ℕ):ENNReal)⁻¹ * volume S := by
  have e : sector b j = fun x => x - ((b.coord j).linear x + b.coord j 0) • b j := by
    funext x
    rw [sector, split_coord]
  rw [e, shift_image, lin_vertex b hb, if_pos rfl, sub_sub_cancel,
    abs_of_pos (by positivity), ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]

lemma sector_law (hb : ∑ j, b j = 0) :
    volumeLaw b = ((d+1:ℕ):ENNReal)⁻¹ •
      (∑ j, (volumeLaw b).map (sector b j)) := by
  have hp : IsProbabilityMeasure (volumeLaw b) := uniformOn_probability (simplex_body b)
  apply Measure.eq_of_le_of_measure_univ_eq
  · apply Measure.le_iff.mpr
    intro S hs
    let C := fun j => S ∩ sector b j '' body b
    have hc : S ∩ body b ⊆ ⋃ j, C j := by
      intro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp (sector_cover b hb hx.2)
      exact mem_iUnion.mpr ⟨j,hx.1,hj⟩
    have he (j : Fin (d+1)) :
        (volume (body b))⁻¹ * volume (C j) =
          ((d+1:ℕ):ENNReal)⁻¹ * ((volumeLaw b).map (sector b j)) S := by
      rw [Measure.map_apply (sector_cont b j).measurable hs, volumeLaw, uniformOn,
        Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (simplex_body b).1.measurableSet,
        mul_left_comm, ← sector_vol b hb, image_preimage_inter]
    rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply, Finset.mul_sum]
    simp_rw [← he]
    rw [← Finset.mul_sum, volumeLaw, uniformOn, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply hs]
    exact mul_le_mul_right (le_trans (measure_mono hc) (measure_iUnion_fintype_le volume C)) _
  · have hn : ((d+1:ℕ):ENNReal) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
      Measure.map_apply (sector_cont b _).measurable MeasurableSet.univ,
      preimage_univ, measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _)]

lemma sector_integral (hb : ∑ j, b j = 0) (f : E d → ℝ)
    (hi : ∀ j, Integrable (fun x => f (sector b j x)) (volumeLaw b)) (hm : Measurable f) :
    (∫ x, f x ∂volumeLaw b) =
      ((d+1:ℕ):ℝ)⁻¹ * ∑ j, ∫ x, f (sector b j x) ∂volumeLaw b := by
  have hm' (j) : Integrable f ((volumeLaw b).map (sector b j)) :=
    (integrable_map_measure hm.aestronglyMeasurable
      (sector_cont b j).measurable.aemeasurable).mpr (hi j)
  conv_lhs => rw [sector_law b hb]
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    integral_finsetSum_measure (fun j _ => hm' j)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_map (sector_cont b j).measurable.aemeasurable hm.aestronglyMeasurable]

end SimplexCone
