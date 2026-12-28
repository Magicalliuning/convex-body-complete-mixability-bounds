import ConePartition
import Mathlib.Analysis.Convex.Gauge

/- The gauge gives the actual boundary point on every nonzero ray. The
value assigned at the origin has no effect on the pushforward. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

open OMA.S_finance_convex_body_complete_mixability
open ConeRows
variable {d : ℕ}

def ray (K : Set (E d)) (x : E d) := (gauge K x)⁻¹ • x

def rayWith (K : Set (E d)) (z x : E d) :=
  if x = 0 then z else ray K x

variable (b : AffineBasis (Fin (d+1)) ℝ (E d))

lemma body_nhds (hb : ∑ j, b j = 0) : body b ∈ 𝓝 0 := by
  rw [← mem_interior_iff_mem_nhds, body, b.interior_convexHull]
  intro j
  rw [coord_zero b hb]
  positivity

lemma ray_meas (hb : ∑ j, b j = 0) : Measurable (ray (body b)) :=
  (continuous_gauge (simplex_body b).2.1 (body_nhds b hb)).measurable.inv.smul measurable_id

lemma rayWith_meas (hb : ∑ j, b j = 0) (z : E d) : Measurable (rayWith (body b) z) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const (ray_meas b hb)

lemma ray_spec (hb : ∑ j, b j = 0) (z x : E d) (hx : x ≠ 0) :
    rayWith (body b) z x ∈ frontier (body b) ∧
    (∃ r : ℝ, 0 < r ∧ rayWith (body b) z x = r • x) ∧
    ∀ t : ℝ, 0 < t → t • x ∈ frontier (body b) → t • x = rayWith (body b) z x := by
  have hg : 0 < gauge (body b) x :=
    (gauge_pos (absorbent_nhds_zero (body_nhds b hb))
      ((simplex_body b).1.isVonNBounded ℝ)).mpr hx
  rw [rayWith, if_neg hx, ray]
  refine ⟨?_, ⟨_, inv_pos.mpr hg, rfl⟩, ?_⟩
  · rw [← gauge_eq_one_iff_mem_frontier (simplex_body b).2.1 (body_nhds b hb),
      gauge_smul_of_nonneg (inv_pos.mpr hg).le, smul_eq_mul, inv_mul_cancel₀ hg.ne']
  · intro t ht he
    rw [← gauge_eq_one_iff_mem_frontier (simplex_body b).2.1 (body_nhds b hb),
      gauge_smul_of_nonneg ht.le, smul_eq_mul] at he
    rw [eq_inv_of_mul_eq_one_left he]

lemma ray_boundary (hb : ∑ j, b j = 0) {x : E d} (hx : x ∈ frontier (body b))
    {t : ℝ} (ht : 0 < t) : ray (body b) (t • x) = x := by
  rw [ray, gauge_smul_of_nonneg ht.le, smul_eq_mul,
    (gauge_eq_one_iff_mem_frontier (simplex_body b).2.1 (body_nhds b hb)).mpr hx,
    mul_one, inv_smul_smul₀ ht.ne']

def coneLaw := (volumeLaw b).map (ray (body b))

lemma origin_null (hd : 0 < d) : ∀ᵐ x ∂volumeLaw b, x ≠ 0 := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  rw [ae_iff, show {x : E d | ¬x ≠ 0} = {0} by ext; simp]
  simp [volumeLaw, uniformOn]

lemma cone_eq (hd : 0 < d) (z : E d) : (volumeLaw b).map (rayWith (body b) z) = coneLaw b := by
  apply Measure.map_congr
  filter_upwards [origin_null b hd] with x hx
  rw [rayWith, if_neg hx]

lemma cone_prob (hb : ∑ j, b j = 0) : IsProbabilityMeasure (coneLaw b) := by
  have := uniformOn_probability (simplex_body b)
  exact Measure.isProbabilityMeasure_map (ray_meas b hb).aemeasurable

def row (j : Fin (d+1)) (s : ℝ) (z : Vec d) : E d := point b (insert j s z)

lemma row_cont (j : Fin (d+1)) : Continuous (fun p : ℝ × Vec d => row b j p.1 p.2) :=
  (cont_point b).comp (insert_cont j)

lemma row_face (j : Fin (d+1)) {z : Vec d} (hz : z ∈ Δ d) :
    row b j 0 z ∈ frontier (body b) := by
  have he := insert_mem j (left_mem_Icc.mpr zero_le_one) hz
  refine ⟨subset_closure (point_mem b he), ?_⟩
  rw [body, b.interior_convexHull]
  intro h
  have ht : 0 < coords b (point b (insert j 0 z)) j := h j
  rw [coords_point b he.2, insert_same] at ht
  exact lt_irrefl _ ht

lemma row_formula (j : Fin (d+1)) (s : ℝ) (z : Vec d) :
    row b j s z = s • b j + (1-s) • (∑ i, z i • b (j.succAbove i)) := by
  rw [row, point, Fin.sum_univ_succAbove _ j, insert_same, Finset.smul_sum]
  simp only [insert_rest, mul_smul]

lemma sector_row (j : Fin (d+1)) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    {z : Vec d} (hz : z ∈ Δ d) : sector b j (row b j s z) = (1-s) • row b j 0 z := by
  have hc : coords b (row b j s z) j = s := by
    rw [row, coords_point b (insert_mem j hs hz).2, insert_same]
  rw [sector, hc, row_formula, row_formula b j 0, zero_smul, zero_add, sub_zero, one_smul,
    add_sub_cancel_left]

lemma row_map {μ : Measure (Vec d)} (h : Law μ) (hd : 0 < d) (j : Fin (d+1)) :
    ((beta d).prod μ).map (fun p => row b j p.1 p.2) = volumeLaw b := by
  rw [← volume_eq b (insert_law h hd j),
    Measure.map_map (cont_point b).measurable (insert_cont j).measurable]
  rfl

lemma row_integral {μ : Measure (Vec d)} (h : Law μ) (hd : 0 < d) (j : Fin (d+1))
    {f : E d → ℝ} (hm : Measurable f) (hi : Integrable f (volumeLaw b)) :
    (∫ x, f x ∂volumeLaw b) =
      ∫ s, ∫ z, f (row b j s z) ∂μ ∂beta d := by
  have := h.prob
  have := beta_prob hd
  rw [← row_map b h hd j] at hi ⊢
  have hm' := (row_cont b j).measurable.aemeasurable (μ := (beta d).prod μ)
  rw [integral_map hm' hm.aestronglyMeasurable]
  exact integral_prod _ (hi.comp_measurable (row_cont b j).measurable)

end SimplexCone
