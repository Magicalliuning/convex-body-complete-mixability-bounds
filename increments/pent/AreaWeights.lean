import OutsideMean

/- Control a negative affine coordinate by the area outside the
triangle. Use the complement moment to bound the centroid weights. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.LocalAreas
open Pair Chord
variable {P : Set E} {a b c z : E} {u v w : ℝ}

lemma opposite_empty_ae (hd : det a b c ≠ 0) (hz : Chord.weight a b c z < 0) :
    volume (cell a b c ∩ cell z b c) = 0 := by
  have he : det z b c = Chord.weight a b c z * det a b c := by
    rw [Chord.weight,div_mul_cancel₀ _ hd,det_next z b c]
  have hk : det z b c ≠ 0 := by rw [he];exact mul_ne_zero hz.ne hd
  apply measure_mono_null _ (ae_iff.mp (ae_det_ne (show det b c a ≠ 0 by rw [det_next];exact hd)))
  rintro p ⟨ha,hb⟩ hn
  have h₁ := ((mem_cell hd).mp ha).1
  have h₂ := ((mem_cell hk).mp hb).1
  have hp := lt_of_le_of_ne h₁ (div_ne_zero hn hd).symm
  have hs : det b c p / det z b c = (det b c p/det a b c) / Chord.weight a b c z := by
    rw [he]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hs] at h₂
  exact (div_neg_of_pos_of_neg hp hz).not_ge h₂

lemma negative_bound (hp : IsPentagon P) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hd : det a b c ≠ 0) (hz : z ∈ P) :
    volume.real (cell a b c) - volume.real P ≤
      volume.real (cell a b c) * Chord.weight a b c z := by
  rcases le_or_gt 0 (Chord.weight a b c z) with h|h
  · exact le_trans (sub_nonpos.mpr (inside_mass hp ha hb hc)) (mul_nonneg measureReal_nonneg h)
  have he : det z b c = Chord.weight a b c z * det a b c := by
    rw [Chord.weight,div_mul_cancel₀ _ hd,det_next z b c]
  have hs : volume.real (cell z b c) = -(volume.real (cell a b c)*Chord.weight a b c z) := by
    rw [weighted_cell,weighted_cell,he,abs_mul,abs_of_neg h]
    ring
  have hm := measureReal_union_add_inter (μ:=volume) (cell_compact z b c).measurableSet
    (cell_compact a b c).measure_lt_top.ne (cell_compact z b c).measure_lt_top.ne
  have hi := measureReal_mono (μ:=volume)
    (union_subset (subset_triangle hp.2.1 ha hb hc) (subset_triangle hp.2.1 hz hb hc))
    hp.1.measure_lt_top.ne
  rw [measureReal_def (s:=cell a b c ∩ cell z b c),opposite_empty_ae hd h,
    ENNReal.toReal_zero,hs] at hm
  linarith only [hm,hi]

lemma moment_coordinate (hd : det a b c ≠ 0) (hm : Moment P a b c z)
    (hu : u+v+w=1) (he : u • a+v • b+w • c=centroid P) :
    3 * volume.real P * u = volume.real (cell a b c) +
      3*(volume.real P-volume.real (cell a b c))*Chord.weight a b c z := by
  rw [← weight_combo hd hu he,Chord.weight,Chord.weight]
  apply mul_right_cancel₀ hd
  rw [mul_assoc,div_mul_cancel₀ _ hd,add_mul,mul_assoc _ (det b c z / det a b c),
    div_mul_cancel₀ _ hd]
  unfold det
  linear_combination (b 1-c 1)*hm 0 + (c 0-b 0)*hm 1

lemma eleven_twelfths (hp : IsPentagon P) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hu : u+v+w=1) (he : u • a+v • b+w • c=centroid P)
    (ht : 11*volume.real P ≤ 12*volume.real (cell a b c)) : 59/198 ≤ u := by
  have hv := area_body hp
  have hk : 0 < volume.real (cell a b c) := by linarith only [ht,hv]
  have hd : det a b c ≠ 0 := by
    intro h
    rw [weighted_cell,h,abs_zero] at hk
    linarith
  obtain ⟨z,hz,hm⟩ := outside_mean hp ha hb hc hd
  have hn := negative_bound hp ha hb hc hd hz
  have hw := moment_coordinate hd hm hu he
  let T := volume.real (cell a b c)
  let V := volume.real P
  have hp' : 0 ≤ V-T := sub_nonneg.mpr (inside_mass hp ha hb hc)
  have ht' : 0 ≤ T/11-(V-T) := by unfold T V;linarith only [ht]
  have hg := mul_nonneg ht' (add_nonneg (div_nonneg hk.le (by norm_num : (0:ℝ) ≤ 11)) hp')
  have hh := mul_le_mul_of_nonneg_left hn hp'
  apply le_of_mul_le_mul_left _ (mul_pos hv hk)
  unfold T V at *
  linarith only [hg,hh,mul_le_mul_of_nonneg_right ht hk.le,
    congrArg (fun x => x * volume.real (cell a b c)) hw]

lemma cycle_mass (a b c : E) : volume.real (cell b c a) = volume.real (cell a b c) := by
  rw [weighted_cell,weighted_cell,det_next]

lemma large_triangle (hp : IsPentagon P) (h : Aligned P a b c u v w)
    (ht : 11*volume.real P ≤ 12*volume.real (cell a b c)) :
    59/198 ≤ u ∧ 59/198 ≤ v ∧ 59/198 ≤ w := by
  have h' := eleven_twelfths hp h.va h.vb h.vc h.unit h.avg ht
  exact ⟨h',h'.trans h.left,(h'.trans h.left).trans h.right⟩

end PentMix.Table.LocalAreas
