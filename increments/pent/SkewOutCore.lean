import SkewFour

/-! General reusable machinery for asymmetric two-parallel-side pentagons
`Skew.beveled 1 u v` at arbitrary copy count `n ≥ 3`, plus exact out-of-band
three-copy column geometry (`0 < v`, `v * (1 + u) ≤ u`, `u < 1`). -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.SkewOut
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open Normalize

/-- Generalized coordinate swap for any copy count `n`. -/
lemma exchange_n {u v : ℝ} {n : ℕ} (h : Published (Skew.beveled 1 u v) n) :
    Published (Skew.beveled 1 v u) n := by
  have hd : det 0 (xy 0 1) (xy 1 0) ≠ 0 := by norm_num [det, xy]
  have hv (x y : ℝ) : frame 0 (xy 0 1) (xy 1 0) (xy x y) = xy y x := by
    rw [frame_xy]; ext j; fin_cases j <;> simp [xy]
  have hi := push h hd 0
  unfold Skew.beveled O B C D E₀ at hi ⊢
  rw [frame_hull5] at hi
  simp only [hv] at hi
  have he : hull5 (xy 0 0) (xy 0 1) (xy u 1) (xy 1 v) (xy 1 0) =
      hull5 (xy 0 0) (xy 1 0) (xy 1 v) (xy u 1) (xy 0 1) := by
    unfold hull5; congr 1; ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  rwa [he] at hi

/-- Generalized scaling for any copy count `n`. -/
lemma scaled_n {R P Q : ℝ} {n : ℕ} (h : Skew.Size R P Q)
    (ht : Published (Skew.beveled R P Q) n) :
    Published (Skew.beveled 1 (P / R) (Q / R)) n := by
  have hd : det 0 (xy R⁻¹ 0) (xy 0 R⁻¹) ≠ 0 := by simp [det, xy, h.r0.ne']
  have hv (x y : ℝ) : frame 0 (xy R⁻¹ 0) (xy 0 R⁻¹) (xy x y) = xy (x * R⁻¹) (y * R⁻¹) := by
    rw [frame_xy]; ext j; fin_cases j <;> simp [xy]
  have hi := push ht hd 0
  unfold Skew.beveled O B C D E₀ at hi ⊢
  rw [frame_hull5] at hi
  simp only [hv, zero_mul, mul_inv_cancel₀ h.r0.ne'] at hi
  simpa only [div_eq_mul_inv] using hi

/-- Embedding of `Skew.beveled 1 u v` into `Skip.Par` for all `0 < u, v < 1`. -/
def bevelSkip (u v : ℝ) : Skip.Par := (1 - u * v, u, v * (1 - u), u)

lemma bevelSkip_valid {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    Skip.Valid (bevelSkip u v) := by
  change Skip.Shape (1 - u * v) u (v * (1 - u)) u
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have huv : u * v < 1 := by nlinarith only [hu, hu1, hv, hv1]
  refine ⟨sub_pos.mpr huv, hu, mul_pos hv h1u, hu, by linarith only [mul_pos hu hv],
    hu1.le, ?_, ?_, ?_⟩
  · nlinarith only [hu, hv1, mul_pos hu (sub_pos.mpr hv1)]
  · nlinarith only [hv1]
  · exact le_of_eq (by ring)

lemma bevelSkip_forward (u v : ℝ) :
    frame (xy 0 1) (xy (-u) (u - 1)) (xy 1 (-1)) '' Skew.beveled 1 u v =
      Skip.body (bevelSkip u v) := by
  rw [Skew.beveled, ← hull5_next O, ← hull5_next (B 1), frame_hull5]
  change _ = Skip.core (1 - u * v) u (v * (1 - u)) u
  rw [Skip.as_hull]
  congr 1 <;> ext j <;> fin_cases j <;>
    norm_num [O, B, C, D, E₀, frame, xy, PiLp.add_apply, PiLp.smul_apply] <;> ring

lemma bevelSkip_back (u v : ℝ) :
    frame (xy 1 u) (xy (-1) (1 - u)) (xy (-1) (-u)) '' Skip.body (bevelSkip u v) =
      Skew.beveled 1 u v := by
  change _ '' Skip.core (1 - u * v) u (v * (1 - u)) u = _
  rw [Skew.beveled, ← hull5_next O, ← hull5_next (B 1), Skip.as_hull, frame_hull5]
  congr 1 <;> ext j <;> fin_cases j <;>
    norm_num [O, B, C, D, E₀, frame, xy, PiLp.add_apply, PiLp.smul_apply] <;> ring

lemma bevel_criterion {u v : ℝ} {n : ℕ} [NeZero n]
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    Published (Skew.beveled 1 u v) n ↔ bevelSkip u v ∈ Skip.feasible n := by
  rw [← Skip.mix_iff (bevelSkip_valid hu hu1 hv hv1),
      ← published_iff (Skip.isPentagon (bevelSkip_valid hu hu1 hv hv1))]
  constructor
  · intro h
    rw [← bevelSkip_forward]
    exact push h (by simp [det, xy]) _
  intro h
  rw [← bevelSkip_back]
  exact push h (by simp [det, xy]) _

/-- Closure lemma for any subset of `(0, 1) × (0, 1)` at any copy count `n ≥ 1`. -/
theorem bevel_closure {S : Set (ℝ × ℝ)} {u v : ℝ} {n : ℕ} [NeZero n]
    (hS : ∀ p ∈ S, 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧ Published (Skew.beveled 1 p.1 p.2) n)
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hmem : (u, v) ∈ closure S) :
    Published (Skew.beveled 1 u v) n := by
  have hc : Continuous (fun p : ℝ × ℝ => bevelSkip p.1 p.2) := by unfold bevelSkip; fun_prop
  have hs : S ⊆ (fun p : ℝ × ℝ => bevelSkip p.1 p.2) ⁻¹' Skip.feasible n := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := hS p hp
    exact (bevel_criterion h1 h2 h3 h4).mp h5
  have he := closure_minimal hs ((Skip.closed_feasible n).preimage hc)
  exact (bevel_criterion hu hu1 hv hv1).mpr (he hmem)

/-- General soundness of weighted signed 3-column tables for any pentagon and any `n ≥ 1`. -/
lemma table_circ_nonneg {P : Set E} {s : E} {n : ℕ} (hp : IsPentagon P)
    {f : C(E, ℝ)} (hf : ∀ x ∈ Dual.slice n P s, 0 ≤ ∑ i, f (x i))
    {a b c : Fin n → E} (ha : a ∈ Dual.slice n P s)
    (hb : b ∈ Dual.slice n P s) (hc : c ∈ Dual.slice n P s)
    {d : Fin n → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (hd : ∀ i, det (a i) (b i) (c i) * d i = w) :
    0 ≤ ∑ i, d i * circulation (edgeInt P f) (a i) (b i) (c i) := by
  have he (i) : d i * circulation (edgeInt P f) (a i) (b i) (c i) =
      w * (2 * tri f (a i) (b i) (c i)) := by
    rw [← row_area hp f (ha.1 i) (hb.1 i) (hc.1 i), ← hd i]
    ring
  simp only [he, ← Finset.mul_sum]
  exact mul_nonneg hw (mul_nonneg (by norm_num) (tri_nonneg hp.2.1 hf ha hb hc))

def TableAdmits (P : Set E) (s : E) (n : ℕ) (F : E → E → ℝ) : Prop :=
  ∀ (a b c : Fin n → E), a ∈ Dual.slice n P s → b ∈ Dual.slice n P s → c ∈ Dual.slice n P s →
    ∀ (d : Fin n → ℝ) (w : ℝ), 0 ≤ w →
      (∀ i, det (a i) (b i) (c i) * d i = w) →
      0 ≤ ∑ i, d i * circulation F (a i) (b i) (c i)

/-- Simpler interface for weighted signed 3-column tables for any pentagon and any `n ≥ 1`. -/
theorem published_of_circ {P : Set E} {a b c d e s : E} {n : ℕ} [NeZero n]
    (hp : IsPentagon P) (hk : Cycle P a b c d e) {W : ℝ} (hW : 0 < W)
    (hmain : ∀ F : E → E → ℝ, PathLaw F → TableAdmits P s n F →
      0 ≤ W * boundary F a b c d e) :
    Published P n := by
  have hj : Joint P n s := by
    apply Dual.joint_of_test hp
    intro f hf
    have ht := hmain (edgeInt P f) (edgeInt_law hp.1 f)
      (fun _ _ _ ha hb hc _ _ hw hd => table_circ_nonneg hp hf ha hb hc hw hd)
    rw [hk.boundary_identity hp] at ht
    rw [uniformOn, integral_smul_measure, smul_eq_mul]
    exact mul_nonneg ENNReal.toReal_nonneg
      (nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right ht hW) (by norm_num))
  apply (published_iff hp _).mpr
  rw [Mix, ← hj.sum_eq_centroid hp]
  exact hj

/-- For any `u, v ∈ (0, 1)`, all-count complete mixability of `Skew.beveled 1 u v`
reduces to counts `3` and `5`. -/
theorem bevel_remaining_counts {u v : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    (∀ n : ℕ, 3 ≤ n → Published (Skew.beveled 1 u v) n) ↔
      Published (Skew.beveled 1 u v) 3 ∧ Published (Skew.beveled 1 u v) 5 := by
  have hp : IsPentagon (Skew.beveled 1 u v) := (Skew.Size.mk hu hv hu1 hv1).pent
  simp_rw [published_iff hp, mix_all_iff]
  exact ⟨fun k => ⟨k.1, k.2.2⟩,
    fun k => ⟨k.1, (published_iff hp 4).mp (Skew.all_cuts ⟨hu, hu1⟩ ⟨hv, hv1⟩), k.2⟩⟩

/-- Helper: build a 3-point slice from membership and sum. -/
lemma mk_slice3 {P : Set E} {s x y z : E}
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (hs : x + y + z = s) :
    ![x, y, z] ∈ Dual.slice 3 P s := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · rw [Fin.sum_univ_three]; exact hs

/-- Helper: build a 5-point slice from membership and sum. -/
lemma mk_slice5 {P : Set E} {s x0 x1 x2 x3 x4 : E}
    (h0 : x0 ∈ P) (h1 : x1 ∈ P) (h2 : x2 ∈ P) (h3 : x3 ∈ P) (h4 : x4 ∈ P)
    (hs : x0 + x1 + x2 + x3 + x4 = s) :
    ![x0, x1, x2, x3, x4] ∈ Dual.slice 5 P s := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · rw [Fin.sum_univ_five]; exact hs

/-- Exact centroid formulas for `Skew.beveled 1 u v`. -/
def denUV (u v : ℝ) : ℝ := 1 + u + v - u * v
def fx (u v : ℝ) : ℝ := (u + v ^ 2 * (1 - u)) / denUV u v
def gy (u v : ℝ) : ℝ := (v + u ^ 2 * (1 - v)) / denUV u v

lemma denUV_pos {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    0 < denUV u v := by
  unfold denUV; nlinarith only [hu, hu1, hv, hv1]

lemma fx_sub_v {u v : ℝ} (hD : denUV u v ≠ 0) :
    denUV u v * (fx u v - v) = u - v * (1 + u) := by
  unfold fx; field_simp [hD]; unfold denUV; ring

lemma gy_sub_u {u v : ℝ} (hD : denUV u v ≠ 0) :
    denUV u v * (gy u v - u) = v - u * (1 + v) := by
  unfold gy; field_simp [hD]; unfold denUV; ring

lemma bevel_slack_p5 {u v : ℝ} (hD : denUV u v ≠ 0) :
    denUV u v * ((1 - u) * (fx u v - v) + (1 - v) * (gy u v - u)) =
      -(u ^ 2 * (1 - v) + v ^ 2 * (1 - u)) := by
  have h1 := fx_sub_v hD
  have h2 := gy_sub_u hD
  linear_combination (1 - u) * h1 + (1 - v) * h2

lemma bevel_size {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    Skew.Size 1 u v := ⟨hu, hv, hu1, hv1⟩

theorem three_centroid_beveled {u v : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    (3 : ℕ) • centroid (Skew.beveled 1 u v) = xy (1 + fx u v) (1 + gy u v) := by
  have hsz := bevel_size hu hu1 hv hv1
  have hk := hsz.order.cycle
  have hD := denUV_pos hu hu1 hv hv1
  have htw : twice O (B 1) (C 1 u) (D 1 v) (E₀ 1) = denUV u v := by
    simp only [twice, O, B, C, D, E₀, det, x0, x1, denUV]; ring
  ext i
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  simp only [PiLp.smul_apply, smul_eq_mul, Nat.cast_ofNat]
  apply mul_left_cancel₀ hD.ne'
  rw [← htw]
  have hm := hk.mean hsz.pent i
  rw [Skew.beveled, hm]
  fin_cases i
  · change det O (B 1) (C 1 u) * (O 0 + B 1 0 + C 1 u 0) +
        det O (C 1 u) (D 1 v) * (O 0 + C 1 u 0 + D 1 v 0) +
        det O (D 1 v) (E₀ 1) * (O 0 + D 1 v 0 + E₀ 1 0) =
      twice O (B 1) (C 1 u) (D 1 v) (E₀ 1) * (1 + fx u v)
    rw [htw]
    simp only [O, B, C, D, E₀, det, x0, x1, fx]
    field_simp [hD.ne']
    unfold denUV; ring
  · change det O (B 1) (C 1 u) * (O 1 + B 1 1 + C 1 u 1) +
        det O (C 1 u) (D 1 v) * (O 1 + C 1 u 1 + D 1 v 1) +
        det O (D 1 v) (E₀ 1) * (O 1 + D 1 v 1 + E₀ 1 1) =
      twice O (B 1) (C 1 u) (D 1 v) (E₀ 1) * (1 + gy u v)
    rw [htw]
    simp only [O, B, C, D, E₀, det, x0, x1, gy]
    field_simp [hD.ne']
    unfold denUV; ring

/-- The three-column auxiliary points for `Skew.beveled 1 u v`. -/
def p5 (u v : ℝ) : E := xy (fx u v) (1 + gy u v - u)
def p6 (u v : ℝ) : E := xy (fx u v) (gy u v)
def p7 (u v : ℝ) : E := xy (fx u v - v) (gy u v)
def pEdgeL (t : ℝ) : E := xy t 0
def pEdgeR (u v t : ℝ) : E := xy (1 + fx u v - v - t) (gy u v)

lemma fx_bounds {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    0 < fx u v ∧ fx u v < 1 := by
  have hD := denUV_pos hu hu1 hv hv1
  constructor
  · apply div_pos _ hD
    nlinarith only [hu, hv, hu1, sq_nonneg v, mul_pos (sq_pos_of_pos hv) (sub_pos.mpr hu1)]
  · unfold fx
    rw [div_lt_one hD]
    unfold denUV
    nlinarith only [hv, hv1, hu1, mul_pos (sub_pos.mpr hv1) (add_pos hv (by norm_num : (0:ℝ) < 1)),
      mul_pos (sub_pos.mpr hu1) (sq_pos_of_pos hv)]

lemma gy_bounds {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    0 < gy u v ∧ gy u v < 1 := by
  have hD := denUV_pos hu hu1 hv hv1
  constructor
  · apply div_pos _ hD
    nlinarith only [hv, hu, hv1, sq_nonneg u, mul_pos (sq_pos_of_pos hu) (sub_pos.mpr hv1)]
  · unfold gy
    rw [div_lt_one hD]
    unfold denUV
    nlinarith only [hu, hu1, hv1, mul_pos (sub_pos.mpr hu1) (add_pos hu (by norm_num : (0:ℝ) < 1)),
      mul_pos (sub_pos.mpr hv1) (sq_pos_of_pos hu)]

lemma gy_le_u {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hband : v ≤ u * (1 + v)) : gy u v ≤ u := by
  have hD := denUV_pos hu hu1 hv hv1
  have h := gy_sub_u hD.ne'
  nlinarith only [h, hD, hband]

lemma v_le_fx {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hout : v * (1 + u) ≤ u) : v ≤ fx u v := by
  have hD := denUV_pos hu hu1 hv hv1
  have h := fx_sub_v hD.ne'
  nlinarith only [h, hD, hout]

/-- Membership of `p5` for all `0 < u < 1`, `0 < v < 1`, `v ≤ u * (1 + v)`. -/
lemma mem_p5 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hband : v ≤ u * (1 + v)) : p5 u v ∈ Skew.beveled 1 u v := by
  have hD := denUV_pos hu hu1 hv hv1
  have hfx := fx_bounds hu hu1 hv hv1
  have hgy := gy_bounds hu hu1 hv hv1
  have hgu := gy_le_u hu hu1 hv hv1 hband
  apply (bevel_size hu hu1 hv hv1).mem
  · exact hfx.1.le
  · change 0 ≤ 1 + gy u v - u; linarith only [hgy.1, hu1]
  · exact hfx.2.le
  · change 1 + gy u v - u ≤ 1; linarith only [hgu]
  · change 0 ≤ 1 ^ 2 - u * v - (1 - u) * fx u v - (1 - v) * (1 + gy u v - u)
    have hneg : (1 - u) * (fx u v - v) + (1 - v) * (gy u v - u) < 0 := by
      have hs := bevel_slack_p5 hD.ne'
      have hp : 0 < u ^ 2 * (1 - v) + v ^ 2 * (1 - u) := by
        nlinarith only [mul_pos (sq_pos_of_pos hu) (sub_pos.mpr hv1),
          mul_pos (sq_pos_of_pos hv) (sub_pos.mpr hu1)]
      nlinarith only [hs, hD, hp]
    linarith only [hneg]

/-- Membership of `p6` for all `0 < u < 1`, `0 < v < 1`, `v ≤ u * (1 + v)`. -/
lemma mem_p6 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hband : v ≤ u * (1 + v)) : p6 u v ∈ Skew.beveled 1 u v := by
  have hfx := fx_bounds hu hu1 hv hv1
  have hgy := gy_bounds hu hu1 hv hv1
  have hgu := gy_le_u hu hu1 hv hv1 hband
  apply (bevel_size hu hu1 hv hv1).mem
  · exact hfx.1.le
  · exact hgy.1.le
  · exact hfx.2.le
  · exact hgy.2.le
  · change 0 ≤ 1 ^ 2 - u * v - (1 - u) * fx u v - (1 - v) * gy u v
    have h1 : (1 - u) * fx u v ≤ 1 - u := by nlinarith only [hfx.2, hu1]
    have h2 : (1 - v) * gy u v ≤ (1 - v) * u := by nlinarith only [hgu, hv1]
    linarith only [h1, h2]

/-- Membership of `p7 = (fx - v, gy)` on the ENTIRE out-of-band region
`0 < u < 1`, `0 < v`, `v * (1 + u) ≤ u`. -/
lemma mem_p7 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v)
    (hout : v * (1 + u) ≤ u) : p7 u v ∈ Skew.beveled 1 u v := by
  have hvu : v < u := by nlinarith only [hu, hv, hout]
  have hv1 : v < 1 := hvu.trans hu1
  have hband : v ≤ u * (1 + v) := by nlinarith only [hu, hv, hvu]
  have hfx := fx_bounds hu hu1 hv hv1
  have hgy := gy_bounds hu hu1 hv hv1
  have hvf := v_le_fx hu hu1 hv hv1 hout
  have hgu := gy_le_u hu hu1 hv hv1 hband
  apply (bevel_size hu hu1 hv hv1).mem
  · change 0 ≤ fx u v - v; linarith only [hvf]
  · exact hgy.1.le
  · change fx u v - v ≤ 1; linarith only [hfx.2, hv]
  · exact hgy.2.le
  · change 0 ≤ 1 ^ 2 - u * v - (1 - u) * (fx u v - v) - (1 - v) * gy u v
    have h1 : (1 - u) * (fx u v - v) ≤ 1 - u := by nlinarith only [hfx.2, hv, hu1]
    have h2 : (1 - v) * gy u v ≤ (1 - v) * u := by nlinarith only [hgu, hv1]
    linarith only [h1, h2]

/-- The three valid 3-point columns on the entire out-of-band region. -/
theorem col_X3 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v)
    (hout : v * (1 + u) ≤ u) :
    ![O, C 1 u, p5 u v] ∈ Dual.slice 3 (Skew.beveled 1 u v) ((3 : ℕ) • centroid (Skew.beveled 1 u v)) := by
  have hvu : v < u := by nlinarith only [hu, hv, hout]
  have hv1 : v < 1 := hvu.trans hu1
  have hband : v ≤ u * (1 + v) := by nlinarith only [hu, hv, hvu]
  have hk := (bevel_size hu hu1 hv hv1).order.cycle
  apply mk_slice3 hk.mem hk.next.next.mem (mem_p5 hu hu1 hv hv1 hband)
  rw [three_centroid_beveled hu hu1 hv hv1]
  ext j; fin_cases j <;> norm_num [O, C, p5, xy, PiLp.add_apply]

theorem col_Y3 {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v)
    (hout : v * (1 + u) ≤ u) :
    ![B 1, E₀ 1, p6 u v] ∈ Dual.slice 3 (Skew.beveled 1 u v) ((3 : ℕ) • centroid (Skew.beveled 1 u v)) := by
  have hvu : v < u := by nlinarith only [hu, hv, hout]
  have hv1 : v < 1 := hvu.trans hu1
  have hband : v ≤ u * (1 + v) := by nlinarith only [hu, hv, hvu]
  have hk := (bevel_size hu hu1 hv hv1).order.cycle
  apply mk_slice3 hk.next.mem hk.next.next.next.next.mem (mem_p6 hu hu1 hv hv1 hband)
  rw [three_centroid_beveled hu hu1 hv hv1]
  ext j; fin_cases j <;> norm_num [B, E₀, p6, xy, PiLp.add_apply]

theorem col_Z3_out {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v)
    (hout : v * (1 + u) ≤ u) :
    ![B 1, D 1 v, p7 u v] ∈ Dual.slice 3 (Skew.beveled 1 u v) ((3 : ℕ) • centroid (Skew.beveled 1 u v)) := by
  have hvu : v < u := by nlinarith only [hu, hv, hout]
  have hv1 : v < 1 := hvu.trans hu1
  have hk := (bevel_size hu hu1 hv hv1).order.cycle
  apply mk_slice3 hk.next.mem hk.next.next.next.mem (mem_p7 hu hu1 hv hout)
  rw [three_centroid_beveled hu hu1 hv hv1]
  ext j; fin_cases j <;> norm_num [B, D, p7, xy, PiLp.add_apply]

/-- Parametric edge-to-edge column `Z3_edge(t) = (D, (t, 0), (1 + fx - v - t, gy))`
for `t ∈ [fx - v, 1]`. -/
theorem col_Z3_edge {u v t : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v)
    (hout : v * (1 + u) ≤ u) (ht0 : fx u v - v ≤ t) (ht1 : t ≤ 1) :
    ![D 1 v, pEdgeL t, pEdgeR u v t] ∈
      Dual.slice 3 (Skew.beveled 1 u v) ((3 : ℕ) • centroid (Skew.beveled 1 u v)) := by
  have hvu : v < u := by nlinarith only [hu, hv, hout]
  have hv1 : v < 1 := hvu.trans hu1
  have hband : v ≤ u * (1 + v) := by nlinarith only [hu, hv, hvu]
  have hsz := bevel_size hu hu1 hv hv1
  have hk := hsz.order.cycle
  have hfx := fx_bounds hu hu1 hv hv1
  have hgy := gy_bounds hu hu1 hv hv1
  have hvf := v_le_fx hu hu1 hv hv1 hout
  have hgu := gy_le_u hu hu1 hv hv1 hband
  have hL : pEdgeL t ∈ Skew.beveled 1 u v := by
    apply hsz.mem
    · change 0 ≤ t; linarith only [hvf, ht0]
    · exact le_rfl
    · exact ht1
    · change (0 : ℝ) ≤ 1; norm_num
    · change 0 ≤ 1 ^ 2 - u * v - (1 - u) * t - (1 - v) * 0
      have h1 : 0 ≤ (1 - u) * (1 - t) := mul_nonneg (sub_pos.mpr hu1).le (sub_nonneg.mpr ht1)
      have h2 : 0 ≤ u * (1 - v) := mul_nonneg hu.le (sub_pos.mpr hv1).le
      linarith only [h1, h2]
  have hR : pEdgeR u v t ∈ Skew.beveled 1 u v := by
    apply hsz.mem
    · change 0 ≤ 1 + fx u v - v - t; linarith only [hvf, ht1]
    · exact hgy.1.le
    · change 1 + fx u v - v - t ≤ 1; linarith only [ht0]
    · exact hgy.2.le
    · change 0 ≤ 1 ^ 2 - u * v - (1 - u) * (1 + fx u v - v - t) - (1 - v) * gy u v
      have h1 : (1 - u) * (1 + fx u v - v - t) ≤ 1 - u := by nlinarith only [ht0, hu1]
      have h2 : (1 - v) * gy u v ≤ (1 - v) * u := by nlinarith only [hgu, hv1]
      linarith only [h1, h2]
  apply mk_slice3 hk.next.next.next.mem hL hR
  rw [three_centroid_beveled hu hu1 hv hv1]
  ext j; fin_cases j <;> norm_num [D, pEdgeL, pEdgeR, xy, PiLp.add_apply]

end PentMix.Table.Param.SkewOut
