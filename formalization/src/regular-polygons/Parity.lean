import Angles

/-! Opposite normals, both signed and unsigned dilation.
In an odd polygon the two directions nearest the opposite direction
give a contracted copy with reversed sign inside the polygon. -/
noncomputable section
open Set Real MeasureTheory
namespace RegularMix.Rest

lemma convex_unit (k : ℕ) (θ : ℝ) : Convex ℝ (polygon k 0 1 θ) := by
  intro x hx y hy a b ha hb he i
  have u := hx i
  have v := hy i
  simp only [PiLp.zero_apply, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at u v ⊢
  linarith [mul_le_mul_of_nonneg_left u ha, mul_le_mul_of_nonneg_left v hb]

lemma inv_unit {k : ℕ} (hk : 3 ≤ k) (j : ℤ) (θ : ℝ) (x : E) (hx : x ∈ polygon k 0 1 θ) :
    cos (step k j) • x ∈ polygon k 0 1 θ := by
  have h1 := (rot_image (by omega : 0 < k) θ j).subset (mem_image_of_mem _ hx)
  have h2 := (rot_image_neg (by omega : 0 < k) θ j).subset (mem_image_of_mem _ hx)
  have h := convex_unit k θ h1 h2 (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rwa [← smul_add, rot_pair, smul_smul, show 1 / 2 * (2 * cos (step k j)) =
    cos (step k j) by ring] at h

lemma even_mem {k : ℕ} (hk : 3 ≤ k) (he : k%2 = 0) (θ : ℝ) (x : E) :
    x ∈ polygon k 0 1 θ ↔ -x ∈ polygon k 0 1 θ := by
  have hj : step k (k/2 : ℕ) = π := by
    have hr : 2 * ((k/2:ℕ):ℝ) = k := by exact_mod_cast (show 2 * (k/2) = k by omega)
    have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    unfold step; rw [Int.cast_natCast, div_eq_iff hp.ne']
    linear_combination π * hr
  have hneg (z : E) (hz : z ∈ polygon k 0 1 θ) : -z ∈ polygon k 0 1 θ := by
    have ht := inv_unit hk (k/2 : ℕ) θ z hz
    rwa [hj, cos_pi, neg_one_smul] at ht
  exact ⟨hneg x, fun hx => by simpa only [neg_neg] using hneg (-x) hx⟩

lemma even_two {k : ℕ} (hk : 3 ≤ k) (he : k%2 = 0) (θ : ℝ) :
    Joint (polygon k 0 1 θ) 2 0 := by
  apply Many.joint_of_test (compact_unit hk θ) (area_unit hk θ)
  intro f hf
  let K := polygon k 0 1 θ
  have hpos (x : E) (hx : x ∈ K) : 0 ≤ f x + f (-x) := by
    have hmem (i : Fin 2) : ![x,-x] i ∈ K := by
      fin_cases i
      · exact hx
      · exact (even_mem hk he θ x).mp hx
    have h := hf ![x,-x] hmem (by rw [Fin.sum_univ_two]; exact add_neg_cancel x)
    rw [Fin.sum_univ_two] at h
    exact h
  have hi := (compact_unit hk θ)
  have hu : IntegrableOn (fun x : E => f (-x)) K MeasureTheory.volume :=
    (f.continuous.comp continuous_neg).continuousOn.integrableOn_compact hi
  have hn := MeasureTheory.setIntegral_nonneg (μ := MeasureTheory.volume) hi.measurableSet hpos
  rw [MeasureTheory.integral_add (f.continuous.continuousOn.integrableOn_compact hi) hu] at hn
  have hn' : (∫ x in K, f (-x)) = ∫ x in K, f x := by
    have hm : (fun x : E => -x) '' K = K := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩; exact (even_mem hk he θ _).mp hy
      · intro hx; exact ⟨-x,(even_mem hk he θ x).mp hx,neg_neg x⟩
    have h := MeasureTheory.Measure.setIntegral_comp_smul MeasureTheory.volume f K
      (show (-1:ℝ) ≠ 0 by norm_num)
    rw [← Set.image_smul, finrank_euclideanSpace_fin] at h
    simp only [neg_one_smul, hm] at h
    norm_num at h
    exact h
  rw [hn'] at hn
  rw [uniformOn, MeasureTheory.integral_smul_measure, smul_eq_mul]
  apply mul_nonneg ENNReal.toReal_nonneg
  change 0 ≤ ∫ x in K, f x
  linarith

private lemma negative_rad {k : ℕ} (hk : 11 ≤ k) (ho : k%2 = 1) (θ : ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 94/100) (x : E) (hx : x ∈ polygon k 0 1 θ) :
    (-s) • x ∈ polygon k 0 1 θ := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hr : 2*((k/2 : ℕ):ℝ) + 1 = k := by exact_mod_cast (show 2*(k/2) + 1 = k by omega)
  have hj : step k (k/2 : ℕ) = π-π/k := by
    unfold step; rw [Int.cast_natCast]
    field_simp
    linear_combination hr
  have h := inv_unit (by omega : 3 ≤ k) (k/2 : ℕ) θ x hx
  rw [hj, cos_pi_sub] at h
  have ha : π / k ≤ 3/10 := by
    rw [div_le_iff₀ hp]
    linarith [pi_lt_d2, show (11:ℝ) ≤ k by exact_mod_cast hk]
  have hc : 94/100 ≤ cos (π/k) := by
    linarith [pow_le_pow_left₀ (show 0 ≤ π/k by positivity) ha 2,
      one_sub_sq_div_two_le_cos (x := π/k)]
  have hc' : 0 < cos (π/k) := by linarith
  have t := unit_shrinks k θ (s / cos (π/k))
    ⟨div_nonneg hs hc'.le, (div_le_one hc').mpr (hu.trans hc)⟩ _ h
  rwa [smul_smul, mul_neg, div_mul_cancel₀ _ hc'.ne'] at t

private lemma reversed_ratio {d : ℝ} (hl : 45/1000 ≤ d) (hu : d ≤ 1/10) :
    3/4 ≤ 2*cos (π/3+d) ∧ 2*cos (π/3+d) ≤ 94/100 := by
  have hp : 0 ≤ d := by linarith
  have hs : 4/100 ≤ sin d := by
    have h := sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [pi_pos] : -(π/2) ≤ 45/1000) (by linarith [pi_gt_three]) hl
    have hx := (abs_le.mp (sin_bound (x := 45/1000) (by norm_num))).1
    norm_num at hx
    linarith
  have hs' := (sin_le hp).trans hu
  have h1 : (17:ℝ)/10 ≤ √3 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), sqrt_nonneg 3]
  have h2 : √3 ≤ 2 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  rw [cos_add, cos_pi_div_three, sin_pi_div_three]
  constructor
  · linarith [mul_le_mul h2 hs' (by linarith : 0 ≤ sin d) (by norm_num),
      pow_le_pow_left₀ hp hu 2, one_sub_sq_div_two_le_cos (x := d)]
  · linarith [mul_le_mul h1 hs (by norm_num) (sqrt_nonneg 3), cos_le_one d]

lemma reversed_three {k : ℕ} (hk : k = 11 ∨ k = 17 ∨ k = 23)
    (θ : ℝ) : Joint (polygon k 0 1 θ) 3 0 := by
  have h3 : 3 ≤ k := by omega
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  let j := (k+1)/6
  let d := π/(3*k)
  have ha : step k j = π/3+d := by
    have hr : 6*(j:ℝ) = k+1 := by exact_mod_cast (show 6*j = k+1 by unfold j; omega)
    unfold step d
    rw [Int.cast_natCast]
    field_simp
    nlinarith [congrArg (fun z : ℝ => π*z) hr]
  have hd : 45/1000 ≤ d := by
    unfold d; rw [le_div_iff₀ (by positivity)]
    linarith [pi_gt_d2,show (k:ℝ) ≤ 23 by exact_mod_cast (show k ≤ 23 by omega)]
  have hd' : d ≤ 1/10 := by
    unfold d; rw [div_le_iff₀ (by positivity)]
    linarith [pi_lt_d2,show (11:ℝ) ≤ k by exact_mod_cast (show 11 ≤ k by omega)]
  let a := step k j
  let s := 2 * cos a
  have h : 3/4 ≤ s ∧ s ≤ 94/100 := by unfold s a; rw [ha]; exact reversed_ratio hd hd'
  let R : Fin 2 → E ≃ₗᵢ[ℝ] E := ![rot a, rot (-a)]
  refine signed_orbit_mix (m := 2) (by decide) (compact_unit h3 θ) (area_unit h3 θ)
    (unit_shrinks k θ) R ?_ (show -s ≠ 0 by linarith [h.1])
    (by nlinarith [h.1,h.2]) (negative_rad (by omega) (by omega) θ (by linarith [h.1]) h.2)
    (by norm_num; nlinarith [h.1]) ?_
  · intro i; fin_cases i
    · exact rot_image (by omega) θ j
    · exact rot_image_neg (by omega) θ j
  · intro x
    rw [Fin.sum_univ_two]
    change (-s) • x + (rot a x + rot (-a) x) = 0
    rw [rot_pair, neg_smul]; exact neg_add_cancel _

end RegularMix.Rest
end
