import SlideLens

/- A parallelogram inside the triangle with the marked vertex. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Slide
open Pair

variable {K T : Set E} {a b e m i j : E} {D : ℝ}

def Half (K : Set E) (a m : E) (D : ℝ) :=
  D * volume.real S ≤ 2 * volume.real (lens K (a+m))

lemma Half.mono (h : Half K a m D) (hc : IsCompact T) (hs : K ⊆ T) :
    Half T a m D :=
  h.trans (mul_le_mul_of_nonneg_left
    (measureReal_mono (inter_subset_inter hs (preimage_mono hs))
      (lens_compact hc _).measure_lt_top.ne) (by norm_num : (0:ℝ) ≤ 2))

def mid (a b : E) := (1/2 : ℝ) • a + (1/2 : ℝ) • b

lemma mid_mem (hk : Convex ℝ K) (ha : a ∈ K) (hb : b ∈ K) : mid a b ∈ K :=
  hk ha hb (by norm_num) (by norm_num) (by norm_num)

lemma cell_mass (h : 0 < det a b e) :
    volume.real (cell a b e) = det a b e * volume.real S := by
  unfold Measure.real cell
  rw [volume_pt_image,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),abs_of_pos h]

lemma double_cell (hk : IsCompact K) (hv : Convex ℝ K) (ha : a ∈ K) (hm : m ∈ K)
    (hi : i ∈ K) (hj : j ∈ K) (hp : 0 < det a i j) (hq : 0 < det m j i) :
    (det a i j + det m j i) * volume.real S ≤ volume.real K := by
  have sub {p q r : E} (h₀ : p ∈ K) (h₁ : q ∈ K) (h₂ : r ∈ K) : cell p q r ⊆ K := by
    rintro _ ⟨z,hz,rfl⟩
    exact pt_mem hv h₀ h₁ h₂ hz
  have hz : volume (cell a i j ∩ cell m j i) = 0 := by
    apply measure_mono_null _ (ae_iff.mp (ae_det_ne (show det i j a ≠ 0 by rw [det_next]; exact hp.ne')))
    rintro x ⟨h₁,h₂⟩ hn
    have h := ((cell_pos hp).mp h₁).1
    have k := ((cell_pos hq).mp h₂).1
    rw [det_swap i j x] at k
    exact hn (le_antisymm (neg_nonneg.mp k) h)
  have hu := measureReal_union_add_inter (cell_compact m j i).measurableSet
    (μ := volume) (cell_compact a i j).measure_lt_top.ne (cell_compact m j i).measure_lt_top.ne
  rw [measureReal_def (s := cell a i j ∩ cell m j i),hz,ENNReal.toReal_zero,
    add_zero,cell_mass hp,cell_mass hq] at hu
  rw [add_mul,← hu]
  exact measureReal_mono (union_subset (sub ha hi hj) (sub hm hj hi)) hk.measure_lt_top.ne

theorem triangle (hk : IsCompact K) (hv : Convex ℝ K) (ha : a ∈ K) (hb : b ∈ K)
    (he : e ∈ K) (hp : 0 < det a b e) :
    Half K a (mid b e) (det a b e) := by
  let m := mid b e
  let i := mid a b
  let j := mid a e
  have hm := mid_mem hv hb he
  have hi := mid_mem hv ha hb
  have hj := mid_mem hv ha he
  have hs : i+j=a+m := by
    ext r
    simp only [i,j,m,mid,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  have d₁ : det a i j = det a b e / 4 := by
    simp only [i,j,mid,det,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  have d₂ : det m j i = det a b e / 4 := by
    simp only [i,j,m,mid,det,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  have h := double_cell (lens_compact hk (a+m)) (lens_convex hv (a+m))
    (a:=a) (m:=m) (i:=i) (j:=j)
    ⟨ha,show a+m-a ∈ K by rw [add_sub_cancel_left]; exact hm⟩
    ⟨hm,show a+m-m ∈ K by rw [add_sub_cancel_right]; exact ha⟩
    ⟨hi,show a+m-i ∈ K by rw [← hs,add_sub_cancel_left]; exact hj⟩
    ⟨hj,show a+m-j ∈ K by rw [← hs,add_sub_cancel_right]; exact hi⟩
    (by rw [d₁]; positivity) (by rw [d₂]; positivity)
  rw [d₁,d₂] at h
  change det a b e * volume.real S ≤ 2 * volume.real (lens K (a+m))
  linarith only [h]

end PentMix.Table.Slide
