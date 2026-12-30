import SkewFiveBase

/-! Exact cut bounds in the two-parallel-pair chart. -/
noncomputable section
open Set
namespace PentMix.Table.Param.SkewCutRange
open PentMix.Table.Param.SkewOut PentMix.Table.Param.SkewFive

variable {u v : ℝ}

theorem two_iff (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    sx u v < 2 ↔ u * ((1 - v) * (4 + 5 * v)) < 1 + v - 5 * v^2 := by
  have hD := denUV_pos hu.1 hu.2 hv.1 hv.2
  have e : 3 * denUV u v * (sx u v - 2) =
      u * ((1 - v) * (4 + 5 * v)) - (1 + v - 5 * v^2) := by
    unfold sx fx
    field_simp [hD.ne']
    unfold denUV
    ring
  rw [← sub_neg, ← sub_neg (b := 1 + v - 5 * v^2), ← e]
  have hp : 0 < 3 * denUV u v := by positivity
  constructor
  · exact fun h => mul_neg_of_pos_of_neg hp h
  · intro h
    by_contra! hh
    exact h.not_ge (mul_nonneg hp.le hh)

/-- The smallest uniform cutoff on u forced by sx < 2. The maximum is at v = 1/10. -/
theorem low_cap (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (hs : sx u v < 2) :
    u < 7 / 27 := by
  have h := (two_iff hu hv).mp hs
  have hA : 0 < (1 - v) * (4 + 5 * v) := mul_pos (sub_pos.mpr hv.2) (by linarith [hv.1])
  apply lt_of_mul_lt_mul_right _ hA.le
  linarith only [h, sq_nonneg (10 * v - 1)]

theorem cap_attained : sx (7 / 27) (1 / 10) = 2 := by
  norm_num [sx, fx, denUV]

theorem cap_at_tenth (hu : u ∈ Ioo (0:ℝ) 1) :
    sx u (1 / 10) < 2 ↔ u < 7 / 27 := by
  rw [two_iff hu (show (1 / 10:ℝ) ∈ Ioo 0 1 from ⟨by norm_num, by norm_num⟩)]
  constructor <;> intro h <;> linarith

theorem low_quarter (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hv' : 1 / 5 ≤ v) (hs : sx u v < 2) : u < 1 / 4 := by
  have h := (two_iff hu hv).mp hs
  have hA : 0 < (1 - v) * (4 + 5 * v) := mul_pos (sub_pos.mpr hv.2) (by linarith)
  apply lt_of_mul_lt_mul_right _ hA.le
  linarith only [h, mul_nonneg hv.1.le (show 0 ≤ 5 * v - 1 by linarith)]

/-- This strengthens the diagonal test by covering the strip just below v = 1/4. -/
theorem mid_floor (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Icc (6 / 25:ℝ) (1 / 2))
    (ha : 1 / 4 ≤ u) (hvu : v ≤ u) :
    2 + (v - 6 / 25) / 2 < sx u v := by
  have hD := denUV_pos hu.1 hu.2 (show 0 < v by linarith [hv.1]) (by linarith [hv.2])
  have e : 150 * denUV u v * (sx u v - (2 + (v - 6 / 25) / 2)) =
      (1 - v) * (218 + 175 * v) * u + (175 * v^2 - 107 * v - 32) := by
    unfold sx fx
    field_simp [hD.ne']
    unfold denUV
    ring
  have hA : 0 < (1 - v) * (218 + 175 * v) :=
    mul_pos (by linarith [hv.2]) (by linarith [hv.1])
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (show 0 ≤ 150 * denUV u v by positivity)
  rw [e]
  rcases le_total v (1 / 4) with h | h
  · linarith only [mul_le_mul_of_nonneg_left ha hA.le, h, sq_nonneg (v - 1 / 4)]
  · have hB : 0 ≤ 2129 / 16 + v * (353 / 4 - 175 * v) := by
      have h₁ : 0 ≤ v := by linarith
      have h₂ : 0 ≤ 353 / 4 - 175 * v := by linarith [hv.2]
      positivity
    linarith only [mul_le_mul_of_nonneg_left hvu hA.le, mul_nonneg (sub_nonneg.mpr h) hB]

/-- A nonempty uncovered cut range is a limitation of the partition alone. -/
theorem nonempty_strip :
    (6 / 25:ℝ) < 51 / 200 ∧ (1 / 4:ℝ) < 51 / 200 ∧
    (51 / 200:ℝ) < 7 / 27 ∧ sx (51 / 200) (1 / 10) < 2 := by
  norm_num [sx, fx, denUV]

end PentMix.Table.Param.SkewCutRange

