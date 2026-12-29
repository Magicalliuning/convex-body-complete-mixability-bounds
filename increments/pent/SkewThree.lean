import SkewFour
import TriBox1
import TriBox2
import TriBox3

/-! Three-copy complete mixability for every convex pentagon with two pairs
of parallel sides in the closed band `0 < u < 1`, `0 < v < 1`,
`u ≤ v * (1 + u)`, `v ≤ u * (1 + v)` (equivalently `|1/u - 1/v| ≤ 1`),
and for every invertible affine image. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Skew3
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open Normalize

/-- Continuous embedding of `beveled 1 u v` into `Skip.Par` for all `0 < u, v < 1`. -/
def skewSkip (u v : ℝ) : Skip.Par := (1 - u * v, u, v * (1 - u), u)

lemma skewValid {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    Skip.Valid (skewSkip u v) := by
  change Skip.Shape (1 - u * v) u (v * (1 - u)) u
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have huv : u * v < 1 := by nlinarith only [hu, hu1, hv, hv1]
  refine ⟨sub_pos.mpr huv, hu, mul_pos hv h1u, hu, by linarith only [mul_pos hu hv],
    hu1.le, ?_, ?_, ?_⟩
  · nlinarith only [hu, hv1, mul_pos hu (sub_pos.mpr hv1)]
  · nlinarith only [hv1]
  · exact le_of_eq (by ring)

lemma skewSkip_forward (u v : ℝ) :
    frame (xy 0 1) (xy (-u) (u - 1)) (xy 1 (-1)) '' Skew.beveled 1 u v = Skip.body (skewSkip u v) := by
  rw [Skew.beveled, ← hull5_next O, ← hull5_next (B 1), frame_hull5]
  change _ = Skip.core (1 - u * v) u (v * (1 - u)) u
  rw [Skip.as_hull]
  congr 1 <;> ext j <;> fin_cases j <;>
    norm_num [O, B, C, D, E₀, frame, xy, PiLp.add_apply, PiLp.smul_apply] <;> ring

lemma skewSkip_back (u v : ℝ) :
    frame (xy 1 u) (xy (-1) (1 - u)) (xy (-1) (-u)) '' Skip.body (skewSkip u v) = Skew.beveled 1 u v := by
  change _ '' Skip.core (1 - u * v) u (v * (1 - u)) u = _
  rw [Skew.beveled, ← hull5_next O, ← hull5_next (B 1), Skip.as_hull, frame_hull5]
  congr 1 <;> ext j <;> fin_cases j <;>
    norm_num [O, B, C, D, E₀, frame, xy, PiLp.add_apply, PiLp.smul_apply] <;> ring

lemma skewCriterion {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    Published (Skew.beveled 1 u v) 3 ↔ skewSkip u v ∈ Skip.feasible 3 := by
  rw [← Skip.mix_iff (skewValid hu hu1 hv hv1),
      ← published_iff (Skip.isPentagon (skewValid hu hu1 hv hv1))]
  constructor
  · intro h
    rw [← skewSkip_forward]
    exact push h (by simp [det, xy]) _
  intro h
  rw [← skewSkip_back]
  exact push h (by simp [det, xy]) _

/-- Open lower half of the band: `0 < u < 1`, `u < v * (1 + u)`, `v < u`. -/
theorem open_band_lower {u v : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hband : u < v * (1 + u)) (hvu : v < u) :
    Published (Skew.beveled 1 u v) 3 := by
  obtain ⟨p, q, hp, hq, hU, hV⟩ := param_inv hu hu1 hband hvu
  rw [← hU, ← hV]
  rcases lt_or_ge p 1 with hp1 | hp1
  · rcases lt_or_ge q 1 with hq1 | hq1
    · exact Box1.covered hp hp1 hq hq1
    · exact Box2.covered hp hp1 hq1
  · exact Box3.covered hp1 hq

/-- Closed lower half of the band: `0 < u < 1`, `u ≤ v * (1 + u)`, `v ≤ u`. -/
theorem closed_band_lower {u v : ℝ} (hu : 0 < u) (hu1 : u < 1)
    (hband : u ≤ v * (1 + u)) (hvu : v ≤ u) :
    Published (Skew.beveled 1 u v) 3 := by
  rcases hvu.eq_or_lt with rfl | hvu'
  · exact three_range hu hu1
  rcases hband.eq_or_lt with hbeq | hband'
  · have hv : 0 < v := pos_of_mul_pos_left (hu.trans_le hband) (by linarith : (0 : ℝ) ≤ 1 + u)
    have hv1 : v < 1 := hvu'.trans hu1
    have hc : Continuous (fun t : ℝ => skewSkip u t) := by unfold skewSkip; fun_prop
    have hs : Ioo v u ⊆ (fun t : ℝ => skewSkip u t) ⁻¹' Skip.feasible 3 := by
      intro t ht
      have htv : 0 < t := hv.trans ht.1
      have htu : t < 1 := ht.2.trans hu1
      have htb : u < t * (1 + u) := by
        calc u = v * (1 + u) := hbeq
          _ < t * (1 + u) := mul_lt_mul_of_pos_right ht.1 (by linarith only [hu])
      exact (skewCriterion hu hu1 htv htu).mp (open_band_lower hu hu1 htb ht.2)
    have he := closure_minimal hs ((Skip.closed_feasible 3).preimage hc)
    rw [closure_Ioo hvu'.ne] at he
    exact (skewCriterion hu hu1 hv hv1).mpr (he ⟨le_rfl, hvu'.le⟩)
  · exact open_band_lower hu hu1 hband' hvu'

/-- Full symmetric band: `0 < u < 1`, `0 < v < 1`, `u ≤ v * (1 + u)`, `v ≤ u * (1 + v)`. -/
theorem band_three {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (h₁ : u ≤ v * (1 + u)) (h₂ : v ≤ u * (1 + v)) :
    Published (Skew.beveled 1 u v) 3 := by
  rcases le_total v u with h | h
  · exact closed_band_lower hu.1 hu.2 h₁ h
  · exact exchange3 (closed_band_lower hv.1 hv.2 h₂ h)

/-- Invertible affine images of the band. -/
theorem affine_three_band {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (h₁ : u ≤ v * (1 + u)) (h₂ : v ≤ u * (1 + v))
    (o r s : E) (hd : det 0 r s ≠ 0) :
    Published (hull5 o (o + r) (o + r + u • s) (o + v • r + s) (o + s)) 3 := by
  have h := push (band_three hu hv h₁ h₂) hd o
  unfold Skew.beveled O B C D E₀ at h
  rw [frame_hull5] at h
  simp only [frame_xy, zero_smul, one_smul, add_zero] at h
  exact h

/-- Intrinsic statement for any convex pentagon `ABCDE` with `AB ∥ DE` and `AE ∥ BC`
whose parallel-side ratios satisfy `|1/u - 1/v| ≤ 1` in area form. -/
theorem parallel_three_band {P : Set E} {a b c d e : E}
    (hp : IsPentagon P) (h : Cycle P a b c d e) (hs : Skew.Pairs a b c d e)
    (h₁ : det a b c * det a b e ≤ det a d e * (det a b e + det a b c))
    (h₂ : det a d e * det a b e ≤ det a b c * (det a b e + det a d e)) :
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
  have hb₁ : u ≤ v * (1 + u) := by
    rw [hu_eq, hv_eq]
    have hd1 : det a b e ≠ 0 := hΔ.ne'
    have hmul : (det a b c / det a b e) * (det a b e * det a b e) ≤
        (det a d e / det a b e * (1 + det a b c / det a b e)) * (det a b e * det a b e) := by
      have hl : (det a b c / det a b e) * (det a b e * det a b e) = det a b c * det a b e := by
        field_simp
      have hr : (det a d e / det a b e * (1 + det a b c / det a b e)) * (det a b e * det a b e) =
          det a d e * (det a b e + det a b c) := by field_simp
      rw [hl, hr]; exact h₁
    exact le_of_mul_le_mul_right hmul (mul_pos hΔ hΔ)
  have hb₂ : v ≤ u * (1 + v) := by
    rw [hu_eq, hv_eq]
    have hd1 : det a b e ≠ 0 := hΔ.ne'
    have hmul : (det a d e / det a b e) * (det a b e * det a b e) ≤
        (det a b c / det a b e * (1 + det a d e / det a b e)) * (det a b e * det a b e) := by
      have hl : (det a d e / det a b e) * (det a b e * det a b e) = det a d e * det a b e := by
        field_simp
      have hr : (det a b c / det a b e * (1 + det a d e / det a b e)) * (det a b e * det a b e) =
          det a b c * (det a b e + det a d e) := by field_simp
      rw [hl, hr]; exact h₂
    exact le_of_mul_le_mul_right hmul (mul_pos hΔ hΔ)
  have hr : det 0 (b - a) (e - a) ≠ 0 := by rw [Slide.chart_det]; exact hΔ.ne'
  have he := affine_three_band hu hv hb₁ hb₂ a (b - a) (e - a) hr
  rw [← hc, ← hd, show a + (b - a) = b by abel, show a + (e - a) = e by abel,
      hull5, ← h.vertices, hp.hull] at he
  exact he

/-- Combining with `SkewFour.parallel_four`, all-count mixability in this band
now depends only on five copies (`n = 5`). -/
theorem remaining_counts_band {P : Set E} {a b c d e : E}
    (hp : IsPentagon P) (h : Cycle P a b c d e) (hs : Skew.Pairs a b c d e)
    (h₁ : det a b c * det a b e ≤ det a d e * (det a b e + det a b c))
    (h₂ : det a d e * det a b e ≤ det a b c * (det a b e + det a d e)) :
    (∀ n : ℕ, 3 ≤ n → Published P n) ↔ Published P 5 := by
  rw [Skew.remaining_counts hp h hs]
  exact ⟨fun k => k.2, fun k => ⟨parallel_three_band hp h hs h₁ h₂, k⟩⟩

end PentMix.Table.Param.Skew3
