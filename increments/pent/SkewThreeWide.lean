import SkewThree
import SkewOutHi

/-! Unified three-copy complete mixability for every two-parallel-side convex
pentagon `Skew.beveled 1 u v` satisfying
`(u ≤ 1 / 2 ∨ u ≤ v * (1 + u)) ∧ (v ≤ 1 / 2 ∨ v ≤ u * (1 + v))`
— combining the in-band proof `SkewThree` (`|1/u - 1/v| ≤ 1`) with the
out-of-band half-quadrant proof `SkewOutHi` (`0 < u ≤ 1/2, 0 < v < u/(1+u)`),
together with its coordinate-exchange partner and invertible affine images. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.SkewThreeWide
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open PentMix.Table.Param.Skew3 PentMix.Table.Param.SkewOutHi
open Normalize

/-- Coordinate-exchange partner of `SkewOutHi.out_band_hi`. -/
theorem out_band_hi_sym {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hv_half : v ≤ 1 / 2)
    (hout : u * (1 + v) < v) : Published (Skew.beveled 1 u v) 3 :=
  exchange3 (out_band_hi hv hv_half hu hout)

/-- Unified 3-copy complete mixability on the union of the band `|1/u - 1/v| ≤ 1`
and the out-of-band region with `u ≤ 1/2` or `v ≤ 1/2` (in particular, all
`0 < u, v ≤ 1/2`). -/
theorem wide_three {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (h₁ : u ≤ 1 / 2 ∨ u ≤ v * (1 + u))
    (h₂ : v ≤ 1 / 2 ∨ v ≤ u * (1 + v)) :
    Published (Skew.beveled 1 u v) 3 := by
  by_cases hb₁ : u ≤ v * (1 + u)
  · by_cases hb₂ : v ≤ u * (1 + v)
    · exact band_three hu hv hb₁ hb₂
    · have hout : u * (1 + v) < v := lt_of_not_ge hb₂
      have hv_half : v ≤ 1 / 2 := h₂.resolve_right hb₂
      exact out_band_hi_sym hu.1 hv.1 hv_half hout
  · have hout : v * (1 + u) < u := lt_of_not_ge hb₁
    have hu_half : u ≤ 1 / 2 := h₁.resolve_right hb₁
    exact out_band_hi hu.1 hu_half hv.1 hout

/-- All two-parallel-side pentagons with both cuts at most `1/2` admit a 3-copy coupling. -/
theorem half_square_three {u v : ℝ} (hu : 0 < u) (hu_half : u ≤ 1 / 2)
    (hv : 0 < v) (hv_half : v ≤ 1 / 2) :
    Published (Skew.beveled 1 u v) 3 :=
  wide_three ⟨hu, by linarith⟩ ⟨hv, by linarith⟩ (Or.inl hu_half) (Or.inl hv_half)

/-- Invertible affine images of `wide_three`. -/
theorem affine_three_wide {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (h₁ : u ≤ 1 / 2 ∨ u ≤ v * (1 + u))
    (h₂ : v ≤ 1 / 2 ∨ v ≤ u * (1 + v))
    (o r s : E) (hd : det 0 r s ≠ 0) :
    Published (hull5 o (o + r) (o + r + u • s) (o + v • r + s) (o + s)) 3 := by
  have h := push (wide_three hu hv h₁ h₂) hd o
  unfold Skew.beveled O B C D E₀ at h
  rw [frame_hull5] at h
  simp only [frame_xy, zero_smul, one_smul, add_zero] at h
  exact h

/-- Intrinsic statement for any convex pentagon `ABCDE` with `AB ∥ DE` and `AE ∥ BC`
in the wide region (either `|1/u - 1/v| ≤ 1` or the larger parallel ratio is `≤ 1/2`). -/
theorem parallel_three_wide {P : Set E} {a b c d e : E}
    (hp : IsPentagon P) (h : Cycle P a b c d e) (hs : Skew.Pairs a b c d e)
    (h₁ : 2 * det a b c ≤ det a b e ∨
      det a b c * det a b e ≤ det a d e * (det a b e + det a b c))
    (h₂ : 2 * det a d e ≤ det a b e ∨
      det a d e * det a b e ≤ det a b c * (det a b e + det a d e)) :
    OMA.S_finance_convex_body_complete_mixability.CompletelyMixable 3
      (OMA.S_finance_convex_body_complete_mixability.uniformOn P) := by
  obtain ⟨u, hu, v, hv, hc, hd⟩ := Skew.recover h hs
  have hΔ : 0 < det a b e := h.abe
  have hu_eq : u = det a b c / det a b e := by
    have he : det a b c = u * det a b e := by
      rw [hc]; simp only [det, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [he, mul_div_cancel_right₀ _ hΔ.ne']
  have hv_eq : v = det a d e / det a b e := by
    have he : det a d e = v * det a b e := by
      rw [hd]; simp only [det, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [he, mul_div_cancel_right₀ _ hΔ.ne']
  have hb₁ : u ≤ 1 / 2 ∨ u ≤ v * (1 + u) := by
    rcases h₁ with hhalf | hband
    · left
      rw [hu_eq, div_le_iff₀ hΔ]
      linarith
    · right
      rw [hu_eq, hv_eq]
      have hd1 : det a b e ≠ 0 := hΔ.ne'
      have hmul : (det a b c / det a b e) * (det a b e * det a b e) ≤
          (det a d e / det a b e * (1 + det a b c / det a b e)) * (det a b e * det a b e) := by
        have hl : (det a b c / det a b e) * (det a b e * det a b e) = det a b c * det a b e := by
          field_simp
        have hr : (det a d e / det a b e * (1 + det a b c / det a b e)) * (det a b e * det a b e) =
            det a d e * (det a b e + det a b c) := by field_simp
        rw [hl, hr]; exact hband
      exact le_of_mul_le_mul_right hmul (mul_pos hΔ hΔ)
  have hb₂ : v ≤ 1 / 2 ∨ v ≤ u * (1 + v) := by
    rcases h₂ with hhalf | hband
    · left
      rw [hv_eq, div_le_iff₀ hΔ]
      linarith
    · right
      rw [hu_eq, hv_eq]
      have hd1 : det a b e ≠ 0 := hΔ.ne'
      have hmul : (det a d e / det a b e) * (det a b e * det a b e) ≤
          (det a b c / det a b e * (1 + det a d e / det a b e)) * (det a b e * det a b e) := by
        have hl : (det a d e / det a b e) * (det a b e * det a b e) = det a d e * det a b e := by
          field_simp
        have hr : (det a b c / det a b e * (1 + det a d e / det a b e)) * (det a b e * det a b e) =
            det a b c * (det a b e + det a d e) := by field_simp
        rw [hl, hr]; exact hband
      exact le_of_mul_le_mul_right hmul (mul_pos hΔ hΔ)
  have hr : det 0 (b - a) (e - a) ≠ 0 := by rw [Slide.chart_det]; exact hΔ.ne'
  have he := affine_three_wide hu hv hb₁ hb₂ a (b - a) (e - a) hr
  rw [← hc, ← hd, show a + (b - a) = b by abel, show a + (e - a) = e by abel,
      hull5, ← h.vertices, hp.hull] at he
  exact he

/-- Combining with `SkewFour.parallel_four`, all-count complete mixability on the
entire wide region now depends only on five copies (`n = 5`). -/
theorem remaining_counts_wide {P : Set E} {a b c d e : E}
    (hp : IsPentagon P) (h : Cycle P a b c d e) (hs : Skew.Pairs a b c d e)
    (h₁ : 2 * det a b c ≤ det a b e ∨
      det a b c * det a b e ≤ det a d e * (det a b e + det a b c))
    (h₂ : 2 * det a d e ≤ det a b e ∨
      det a d e * det a b e ≤ det a b c * (det a b e + det a d e)) :
    (∀ n : ℕ, 3 ≤ n → Published P n) ↔ Published P 5 := by
  rw [Skew.remaining_counts hp h hs]
  exact ⟨fun k => k.2, fun k => ⟨parallel_three_wide hp h hs h₁ h₂, k⟩⟩

end PentMix.Table.Param.SkewThreeWide
