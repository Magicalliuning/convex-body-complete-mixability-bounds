import SkewOutCore

/-! Rational inverse coordinates for the entire out-of-band region
`0 < u < 1, 0 < v, v * (1 + u) < u`:
  `u = 1 / (1 + s)`, `v = 1 / (2 + s + t)` with `(s, t) ∈ (0, ∞) × (0, ∞)`.
In these coordinates the common denominator of `fx - v` and `gy - u` is just
  `D_st(s, t) = s^2 + s*t + 5*s + 2*t + 4`,
and `fx - v = t / D_st`, `gy - u = -(2 + t) / D_st`!
Likewise for the entire lower triangle `0 < v < u < 1`,
  `u = 1 / (1 + s)`, `v = 1 / (1 + s + r)` with `(s, r) ∈ (0, ∞) × (0, ∞)`
gives `D_sr(s, r) = s^2 + s*r + 4*s + 2*r + 2`, `fx - v = (r - 1)/D_sr`, `gy - u = -(r + 1)/D_sr`. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.SkewOut
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open Normalize

def Dsr (s r : ℝ) : ℝ := s ^ 2 + s * r + 4 * s + 2 * r + 2
def Dst (s t : ℝ) : ℝ := s ^ 2 + s * t + 5 * s + 2 * t + 4

lemma Dsr_pos {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : 0 < Dsr s r := by
  unfold Dsr; positivity

lemma Dst_pos {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : 0 < Dst s t := by
  unfold Dst; positivity

lemma Dsr_shift (s t : ℝ) : Dsr s (1 + t) = Dst s t := by
  unfold Dsr Dst; ring

lemma sr_inv {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hvu : v < u) :
    ∃ s r : ℝ, 0 < s ∧ 0 < r ∧ u = 1 / (1 + s) ∧ v = 1 / (1 + s + r) := by
  refine ⟨1 / u - 1, 1 / v - 1 / u, ?_, ?_, ?_, ?_⟩
  · have : 1 < 1 / u := (one_lt_div hu).mpr hu1; linarith
  · have : 1 / u < 1 / v := one_div_lt_one_div_of_lt hv hvu; linarith
  · field_simp [hu.ne']; ring
  · field_simp [hu.ne', hv.ne']; ring

lemma st_inv {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v)
    (hout : v * (1 + u) < u) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ u = 1 / (1 + s) ∧ v = 1 / (2 + s + t) := by
  refine ⟨1 / u - 1, 1 / v - 1 / u - 1, ?_, ?_, ?_, ?_⟩
  · have : 1 < 1 / u := (one_lt_div hu).mpr hu1; linarith
  · have h1 : 1 + u < u / v := (lt_div_iff₀ hv).mpr (by linarith only [hout])
    have h2 : 1 / u + 1 < 1 / v := by
      have := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hu)
      have hl : u⁻¹ * (1 + u) = 1 / u + 1 := by field_simp [hu.ne']
      have hr : u⁻¹ * (u / v) = 1 / v := by field_simp [hu.ne', hv.ne']
      rwa [hl, hr] at this
    linarith
  · field_simp [hu.ne']; ring
  · have hsum : 2 + (1 / u - 1) + (1 / v - 1 / u - 1) = 1 / v := by ring
    rw [hsum, one_div_one_div]

lemma denUV_sr {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    denUV (1 / (1 + s)) (1 / (1 + s + r)) = Dsr s r / ((1 + s) * (1 + s + r)) := by
  have h1 : 0 < 1 + s := by linarith
  have h2 : 0 < 1 + s + r := by linarith
  unfold denUV Dsr
  field_simp [h1.ne', h2.ne']
  ring

lemma fx_sr {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    fx (1 / (1 + s)) (1 / (1 + s + r)) = 1 / (1 + s + r) + (r - 1) / Dsr s r := by
  have h1 : 0 < 1 + s := by linarith
  have h2 : 0 < 1 + s + r := by linarith
  have hD := Dsr_pos hs hr
  have hden := denUV_sr hs hr
  have hf := fx_sub_v (u := 1 / (1 + s)) (v := 1 / (1 + s + r))
    (by rw [hden]; exact (div_pos hD (mul_pos h1 h2)).ne')
  rw [hden] at hf
  have hrhs : 1 / (1 + s) - 1 / (1 + s + r) * (1 + 1 / (1 + s)) =
      (r - 1) / ((1 + s) * (1 + s + r)) := by
    field_simp [h1.ne', h2.ne']; ring
  rw [hrhs] at hf
  have hsub : fx (1 / (1 + s)) (1 / (1 + s + r)) - 1 / (1 + s + r) = (r - 1) / Dsr s r := by
    apply mul_left_cancel₀ hD.ne'
    have hmul : Dsr s r * (fx (1 / (1 + s)) (1 / (1 + s + r)) - 1 / (1 + s + r)) =
        (1 + s) * (1 + s + r) * (Dsr s r / ((1 + s) * (1 + s + r)) *
          (fx (1 / (1 + s)) (1 / (1 + s + r)) - 1 / (1 + s + r))) := by
      field_simp [h1.ne', h2.ne']
    rw [hmul, hf]
    field_simp [h1.ne', h2.ne', hD.ne']
  linarith only [hsub]

lemma gy_sr {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    gy (1 / (1 + s)) (1 / (1 + s + r)) = 1 / (1 + s) - (r + 1) / Dsr s r := by
  have h1 : 0 < 1 + s := by linarith
  have h2 : 0 < 1 + s + r := by linarith
  have hD := Dsr_pos hs hr
  have hden := denUV_sr hs hr
  have hg := gy_sub_u (u := 1 / (1 + s)) (v := 1 / (1 + s + r))
    (by rw [hden]; exact (div_pos hD (mul_pos h1 h2)).ne')
  rw [hden] at hg
  have hrhs : 1 / (1 + s + r) - 1 / (1 + s) * (1 + 1 / (1 + s + r)) =
      -(r + 1) / ((1 + s) * (1 + s + r)) := by
    field_simp [h1.ne', h2.ne']; ring
  rw [hrhs] at hg
  have hsub : gy (1 / (1 + s)) (1 / (1 + s + r)) - 1 / (1 + s) = -(r + 1) / Dsr s r := by
    apply mul_left_cancel₀ hD.ne'
    have hmul : Dsr s r * (gy (1 / (1 + s)) (1 / (1 + s + r)) - 1 / (1 + s)) =
        (1 + s) * (1 + s + r) * (Dsr s r / ((1 + s) * (1 + s + r)) *
          (gy (1 / (1 + s)) (1 / (1 + s + r)) - 1 / (1 + s))) := by
      field_simp [h1.ne', h2.ne']
    rw [hmul, hg]
    field_simp [h1.ne', h2.ne', hD.ne']
  rw [neg_div] at hsub
  linarith only [hsub]

/-- Direct reduction of out-of-band `n = 3` to the single positive quadrant `(s, t) > 0`. -/
theorem out_of_band_of_st
    (h : ∀ s t : ℝ, 0 < s → 0 < t →
      Published (Skew.beveled 1 (1 / (1 + s)) (1 / (2 + s + t))) 3)
    {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hout : v * (1 + u) < u) :
    Published (Skew.beveled 1 u v) 3 := by
  obtain ⟨s, t, hs, ht, rfl, rfl⟩ := st_inv hu hu1 hv hout
  exact h s t hs ht

/-- Direct reduction of full lower triangle `0 < v < u < 1` at any count `n` to `(s, r) > 0`. -/
theorem lower_of_sr {n : ℕ}
    (h : ∀ s r : ℝ, 0 < s → 0 < r →
      Published (Skew.beveled 1 (1 / (1 + s)) (1 / (1 + s + r))) n)
    {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hvu : v < u) :
    Published (Skew.beveled 1 u v) n := by
  obtain ⟨s, r, hs, hr, rfl, rfl⟩ := sr_inv hu hu1 hv hvu
  exact h s r hs hr

/-- Scaled polynomial coordinates of the 8 out-of-band vertices on `(s, t) ∈ (0, ∞)²`.
Common scale factor: `R(s, t) = (1 + s) * (2 + s + t) * Dst s t`. -/
def scaleST (s t : ℝ) : ℝ := (1 + s) * (2 + s + t) * Dst s t
def cutUST (s t : ℝ) : ℝ := (2 + s + t) * Dst s t
def cutVST (s t : ℝ) : ℝ := (1 + s) * Dst s t

lemma size_st {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Skew.Size (scaleST s t) (cutUST s t) (cutVST s t) := by
  have h1 : 0 < 1 + s := by linarith
  have h2 : 0 < 2 + s + t := by linarith
  have hD := Dst_pos hs ht
  refine ⟨mul_pos h2 hD, mul_pos h1 hD, ?_, ?_⟩
  · change (2 + s + t) * Dst s t < (1 + s) * (2 + s + t) * Dst s t
    nlinarith only [hs, h2, hD, mul_pos h2 hD]
  · change (1 + s) * Dst s t < (1 + s) * (2 + s + t) * Dst s t
    nlinarith only [ht, h1, hD, mul_pos h1 hD]

theorem unscale_st {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {n : ℕ}
    (h : Published (Skew.beveled (scaleST s t) (cutUST s t) (cutVST s t)) n) :
    Published (Skew.beveled 1 (1 / (1 + s)) (1 / (2 + s + t))) n := by
  have hsz := size_st hs ht
  have hsc := scaled_n hsz h
  have h1 : (1 + s) ≠ 0 := by linarith
  have h2 : (2 + s + t) ≠ 0 := by linarith
  have hD : Dst s t ≠ 0 := (Dst_pos hs ht).ne'
  have hU : cutUST s t / scaleST s t = 1 / (1 + s) := by
    unfold cutUST scaleST; field_simp [h1, h2, hD]
  have hV : cutVST s t / scaleST s t = 1 / (2 + s + t) := by
    unfold cutVST scaleST; field_simp [h1, h2, hD]
  rwa [hU, hV] at hsc

def p5ST (s t : ℝ) : E :=
  xy ((1 + s) * (Dst s t + t * (2 + s + t))) ((1 + s) * (2 + s + t) * (Dst s t - (2 + t)))
def p6ST (s t : ℝ) : E :=
  xy ((1 + s) * (Dst s t + t * (2 + s + t))) ((2 + s + t) * (Dst s t - (1 + s) * (2 + t)))
def p7ST (s t : ℝ) : E :=
  xy (t * (1 + s) * (2 + s + t)) ((2 + s + t) * (Dst s t - (1 + s) * (2 + t)))
def sumST (s t : ℝ) : E :=
  xy ((1 + s) * ((2 + s + t) * Dst s t + Dst s t + t * (2 + s + t)))
     ((2 + s + t) * ((1 + s) * Dst s t + Dst s t - (1 + s) * (2 + t)))

lemma p5ST_mem {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    p5ST s t ∈ Skew.beveled (scaleST s t) (cutUST s t) (cutVST s t) := by
  apply (size_st hs ht).mem
  · change 0 ≤ (1 + s) * (Dst s t + t * (2 + s + t))
    have := Dst_pos hs ht; positivity
  · change 0 ≤ (1 + s) * (2 + s + t) * (Dst s t - (2 + t))
    have hsub : 0 ≤ Dst s t - (2 + t) := by unfold Dst; nlinarith only [hs, ht, sq_nonneg s]
    positivity
  · change (1 + s) * (Dst s t + t * (2 + s + t)) ≤ scaleST s t
    unfold scaleST Dst; nlinarith only [hs, ht, sq_nonneg s, sq_nonneg t,
      mul_pos hs (sq_pos_of_pos hs), mul_pos ht hs]
  · change (1 + s) * (2 + s + t) * (Dst s t - (2 + t)) ≤ scaleST s t
    unfold scaleST; nlinarith only [hs, ht, mul_pos (by linarith : (0:ℝ) < 1 + s) (by linarith : (0:ℝ) < 2 + s + t)]
  · change 0 ≤ scaleST s t ^ 2 - cutUST s t * cutVST s t -
      (scaleST s t - cutUST s t) * ((1 + s) * (Dst s t + t * (2 + s + t))) -
      (scaleST s t - cutVST s t) * ((1 + s) * (2 + s + t) * (Dst s t - (2 + t)))
    have hid : scaleST s t ^ 2 - cutUST s t * cutVST s t -
        (scaleST s t - cutUST s t) * ((1 + s) * (Dst s t + t * (2 + s + t))) -
        (scaleST s t - cutVST s t) * ((1 + s) * (2 + s + t) * (Dst s t - (2 + t))) =
      (1 + s) * (2 + s + t) * Dst s t *
        ((1 + s + t) * (2 + s + t) + s * (1 + s)) := by
      unfold scaleST cutUST cutVST Dst; ring
    rw [hid]
    have := Dst_pos hs ht
    positivity

lemma p6ST_mem {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    p6ST s t ∈ Skew.beveled (scaleST s t) (cutUST s t) (cutVST s t) := by
  have h1 : 0 < 1 + s := by linarith
  have h2 : 0 < 2 + s + t := by linarith
  have hD := Dst_pos hs ht
  have hsub : 0 < Dst s t - (1 + s) * (2 + t) := by
    have : Dst s t - (1 + s) * (2 + t) = s ^ 2 + 3 * s + t + 2 := by unfold Dst; ring
    rw [this]; positivity
  have hfx : (1 + s) * (Dst s t + t * (2 + s + t)) ≤ scaleST s t := by
    have hid : scaleST s t - (1 + s) * (Dst s t + t * (2 + s + t)) =
        (1 + s) * ((1 + s + t) * Dst s t - t * (2 + s + t)) := by unfold scaleST; ring
    have hinner : (1 + s + t) * Dst s t - t * (2 + s + t) =
        s ^ 3 + 2 * s ^ 2 * t + 6 * s ^ 2 + s * t ^ 2 + 7 * s * t + 9 * s + t ^ 2 + 4 * t + 4 := by
      unfold Dst; ring
    have hpos : 0 ≤ scaleST s t - (1 + s) * (Dst s t + t * (2 + s + t)) := by
      rw [hid, hinner]; positivity
    linarith
  have hgy : (2 + s + t) * (Dst s t - (1 + s) * (2 + t)) ≤ cutUST s t := by
    have hid : cutUST s t - (2 + s + t) * (Dst s t - (1 + s) * (2 + t)) =
        (2 + s + t) * (1 + s) * (2 + t) := by unfold cutUST; ring
    have hpos : 0 ≤ cutUST s t - (2 + s + t) * (Dst s t - (1 + s) * (2 + t)) := by
      rw [hid]; positivity
    linarith
  have hs1 : 0 ≤ scaleST s t - cutUST s t := by
    have hid : scaleST s t - cutUST s t = s * (2 + s + t) * Dst s t := by
      unfold scaleST cutUST; ring
    rw [hid]; positivity
  have hs2 : 0 ≤ scaleST s t - cutVST s t := by
    have hid : scaleST s t - cutVST s t = (1 + s) * (1 + s + t) * Dst s t := by
      unfold scaleST cutVST; ring
    rw [hid]; positivity
  apply (size_st hs ht).mem
  · change 0 ≤ (1 + s) * (Dst s t + t * (2 + s + t)); positivity
  · change 0 ≤ (2 + s + t) * (Dst s t - (1 + s) * (2 + t)); positivity
  · exact hfx
  · change (2 + s + t) * (Dst s t - (1 + s) * (2 + t)) ≤ scaleST s t; linarith
  · change 0 ≤ scaleST s t ^ 2 - cutUST s t * cutVST s t -
      (scaleST s t - cutUST s t) * ((1 + s) * (Dst s t + t * (2 + s + t))) -
      (scaleST s t - cutVST s t) * ((2 + s + t) * (Dst s t - (1 + s) * (2 + t)))
    nlinarith only [hfx, hgy, hs1, hs2]

lemma p7ST_mem {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    p7ST s t ∈ Skew.beveled (scaleST s t) (cutUST s t) (cutVST s t) := by
  have h1 : 0 < 1 + s := by linarith
  have h2 : 0 < 2 + s + t := by linarith
  have hD := Dst_pos hs ht
  have hsub : 0 < Dst s t - (1 + s) * (2 + t) := by
    have : Dst s t - (1 + s) * (2 + t) = s ^ 2 + 3 * s + t + 2 := by unfold Dst; ring
    rw [this]; positivity
  have hfx : t * (1 + s) * (2 + s + t) ≤ scaleST s t := by
    have hid : scaleST s t - t * (1 + s) * (2 + s + t) =
        (1 + s) * (2 + s + t) * (s ^ 2 + s * t + 5 * s + t + 4) := by
      unfold scaleST Dst; ring
    have hpos : 0 ≤ scaleST s t - t * (1 + s) * (2 + s + t) := by rw [hid]; positivity
    linarith
  have hgy : (2 + s + t) * (Dst s t - (1 + s) * (2 + t)) ≤ cutUST s t := by
    have hid : cutUST s t - (2 + s + t) * (Dst s t - (1 + s) * (2 + t)) =
        (2 + s + t) * (1 + s) * (2 + t) := by unfold cutUST; ring
    have hpos : 0 ≤ cutUST s t - (2 + s + t) * (Dst s t - (1 + s) * (2 + t)) := by
      rw [hid]; positivity
    linarith
  have hs1 : 0 ≤ scaleST s t - cutUST s t := by
    have hid : scaleST s t - cutUST s t = s * (2 + s + t) * Dst s t := by
      unfold scaleST cutUST; ring
    rw [hid]; positivity
  have hs2 : 0 ≤ scaleST s t - cutVST s t := by
    have hid : scaleST s t - cutVST s t = (1 + s) * (1 + s + t) * Dst s t := by
      unfold scaleST cutVST; ring
    rw [hid]; positivity
  apply (size_st hs ht).mem
  · change 0 ≤ t * (1 + s) * (2 + s + t); positivity
  · change 0 ≤ (2 + s + t) * (Dst s t - (1 + s) * (2 + t)); positivity
  · exact hfx
  · change (2 + s + t) * (Dst s t - (1 + s) * (2 + t)) ≤ scaleST s t; linarith
  · change 0 ≤ scaleST s t ^ 2 - cutUST s t * cutVST s t -
      (scaleST s t - cutUST s t) * (t * (1 + s) * (2 + s + t)) -
      (scaleST s t - cutVST s t) * ((2 + s + t) * (Dst s t - (1 + s) * (2 + t)))
    nlinarith only [hfx, hgy, hs1, hs2]

lemma slice_X3_ST {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ![O, C (scaleST s t) (cutUST s t), p5ST s t] ∈
      Dual.slice 3 (Skew.beveled (scaleST s t) (cutUST s t) (cutVST s t)) (sumST s t) := by
  have hk := (size_st hs ht).order.cycle
  apply mk_slice3 hk.mem hk.next.next.mem (p5ST_mem hs ht)
  ext j; fin_cases j <;>
    norm_num [O, C, p5ST, sumST, scaleST, cutUST, xy, PiLp.add_apply] <;> ring

lemma slice_Y3_ST {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ![B (scaleST s t), E₀ (scaleST s t), p6ST s t] ∈
      Dual.slice 3 (Skew.beveled (scaleST s t) (cutUST s t) (cutVST s t)) (sumST s t) := by
  have hk := (size_st hs ht).order.cycle
  apply mk_slice3 hk.next.mem hk.next.next.next.next.mem (p6ST_mem hs ht)
  ext j; fin_cases j <;>
    norm_num [B, E₀, p6ST, sumST, scaleST, cutVST, xy, PiLp.add_apply] <;> ring

lemma slice_Z3_ST {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ![B (scaleST s t), D (scaleST s t) (cutVST s t), p7ST s t] ∈
      Dual.slice 3 (Skew.beveled (scaleST s t) (cutUST s t) (cutVST s t)) (sumST s t) := by
  have hk := (size_st hs ht).order.cycle
  apply mk_slice3 hk.next.mem hk.next.next.next.mem (p7ST_mem hs ht)
  ext j; fin_cases j <;>
    norm_num [B, D, p7ST, sumST, scaleST, cutVST, xy, PiLp.add_apply] <;> ring

end PentMix.Table.Param.SkewOut
