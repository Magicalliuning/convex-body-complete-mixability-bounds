import JoinBlocks
import Contraction
import Plane
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Three exceptional cases are obtained from genuine rotation orbits with
one smaller copy. The fourth assertion is two blocks of four on the same body. -/
noncomputable section
open Real Set MeasureTheory
namespace RegularMix.Rest

lemma unit_shrinks (k : ℕ) (θ : ℝ) : Shrinks (polygon k 0 1 θ) := by
  intro t ht x hx i
  have he := hx i
  simp only [PiLp.zero_apply, sub_zero, PiLp.smul_apply, smul_eq_mul] at he ⊢
  rw [mul_assoc, mul_assoc, ← mul_add]
  exact (mul_le_of_le_one_right ht.1 he).trans ht.2

lemma three_of_pair {k : ℕ} (hk : 3 ≤ k) (j : ℤ) (s : ℝ)
    (he : s + 2 * cos (step k j) = 0) (hs : 0 < s) (hs' : s ≤ 1)
    (ha : 1 ≤ 2*s^2) (θ : ℝ) : Joint (polygon k 0 1 θ) 3 0 := by
  let a := step k j
  let R : Fin 2 → E ≃ₗᵢ[ℝ] E := ![rot a, rot (-a)]
  refine orbit_mix (m := 2) (by decide) (compact_unit hk θ) (area_unit hk θ)
    (unit_shrinks k θ) R ?_ hs hs' (by norm_num; exact ha) ?_
  · intro i; fin_cases i
    · exact rot_image (by omega) θ j
    · exact rot_image_neg (by omega) θ j
  · intro x
    rw [Fin.sum_univ_two]
    change s • x + (rot a x + rot (-a) x) = 0
    rw [rot_pair, ← add_smul, show s + 2 * cos a = 0 from he, zero_smul]

lemma four_of_pair {k : ℕ} (hk : 3 ≤ k) (j : ℤ) (s : ℝ)
    (he : s + 2 * cos (step k j) + 1 = 0) (hs : 0 < s) (hs' : s ≤ 1)
    (ha : 1 ≤ 3*s^2) (θ : ℝ) : Joint (polygon k 0 1 θ) 4 0 := by
  let a := step k j
  let R : Fin 3 → E ≃ₗᵢ[ℝ] E := ![rot a, rot (-a), LinearIsometryEquiv.refl ℝ E]
  refine orbit_mix (m := 3) (by decide) (compact_unit hk θ) (area_unit hk θ)
    (unit_shrinks k θ) R ?_ hs hs' (by norm_num; exact ha) ?_
  · intro i; fin_cases i
    · exact rot_image (by omega) θ j
    · exact rot_image_neg (by omega) θ j
    · exact image_id _
  · intro x
    rw [Fin.sum_univ_three]
    change s • x + (rot a x + rot (-a) x + x) = 0
    rw [rot_pair, ← add_assoc, ← add_smul, show s + 2 * cos a = -1 by linarith, neg_one_smul,
      neg_add_cancel]

lemma five_of_pairs {k : ℕ} (hk : 3 ≤ k) (j l : ℤ) (s : ℝ)
    (he : s + 2 * cos (step k j) + 2 * cos (step k l) = 0)
    (hs : 1/2 ≤ s) (hs' : s ≤ 1) (θ : ℝ) : Joint (polygon k 0 1 θ) 5 0 := by
  let a := step k j
  let b := step k l
  let R : Fin 4 → E ≃ₗᵢ[ℝ] E := ![rot a, rot (-a), rot b, rot (-b)]
  refine orbit_mix (m := 4) (by decide) (compact_unit hk θ) (area_unit hk θ)
    (unit_shrinks k θ) R ?_ (show 0 < s by linarith) hs' (by norm_num; nlinarith) ?_
  · intro i; fin_cases i
    · exact rot_image (by omega) θ j
    · exact rot_image_neg (by omega) θ j
    · exact rot_image (by omega) θ l
    · exact rot_image_neg (by omega) θ l
  · intro x
    rw [Fin.sum_univ_four]
    change s • x + (rot a x + rot (-a) x + rot b x + rot (-b) x) = 0
    rw [add_assoc (rot a x + rot (-a) x), rot_pair, rot_pair, ← add_assoc,
      ← add_smul, ← add_smul, show s + 2 * cos a + 2 * cos b = 0 from he, zero_smul]

lemma four_ge_five {k : ℕ} (hk : 5 ≤ k) (θ : ℝ) : Joint (polygon k 0 1 θ) 4 0 := by
  let j := k / 2
  have hkj : k - 1 ≤ 2 * j ∧ 2*j ≤ k := by unfold j; omega
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1 : (4:ℝ)*k ≤ 10 * (j:ℝ) := by exact_mod_cast (show 4*k ≤ 10*j by omega)
  have h2 : 2 * (j:ℝ) ≤ k := by exact_mod_cast hkj.2
  have hlo : π - π/5 ≤ step k j := by
    unfold step
    rw [Int.cast_natCast, le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left h1 pi_pos.le]
  have hhi : step k j ≤ π := by
    unfold step
    rw [Int.cast_natCast, div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left h2 pi_pos.le]
  have hc := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0 ≤ π - π/5) hhi hlo
  rw [cos_pi_sub, cos_pi_div_five] at hc
  have h5 : 11/5 < √5 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  let s := -2 * cos (step k j) - 1
  have hs : 3/5 < s := by unfold s; linarith
  exact four_of_pair (by omega) j s (by unfold s; ring) (by linarith)
    (by unfold s; linarith [neg_one_le_cos (step k j)]) (by nlinarith) θ

lemma five_small {k : ℕ} (hk : 7 ≤ k) (hk' : k ≤ 11)
    (j : ℤ) (hj : 4*j = (k:ℤ)+1) (θ : ℝ) : Joint (polygon k 0 1 θ) 5 0 := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hr : 4*(j:ℝ) = k+1 := by exact_mod_cast hj
  let a := π/(2*k)
  have ha : (13:ℝ)/100 ≤ a := by
    unfold a
    rw [le_div_iff₀ (by positivity)]
    linarith [show (k:ℝ) ≤ 11 by exact_mod_cast hk', pi_gt_three]
  have hb : a ≤ 1/4 := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    linarith [show (7:ℝ) ≤ k by exact_mod_cast hk, pi_lt_d2]
  have hc : cos (step k j) = -sin a := by
    rw [show step k j = π/2 - (-a) by
      unfold step a
      field_simp
      nlinarith [congrArg (fun t => π*t) hr]]
    rw [cos_pi_div_two_sub, sin_neg]
  have hd : 1/8 ≤ sin a := by
    have h := sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [pi_pos] : -(π/2) ≤ 13/100) (by linarith [pi_gt_three]) ha
    have hl := (abs_le.mp (sin_bound (x := 13/100) (by norm_num))).1
    norm_num at hl
    linarith
  exact five_of_pairs (by omega) j j (4 * sin a) (by rw [hc]; ring) (by linarith)
    (by linarith [Real.sin_le (by linarith : 0 ≤ a)]) θ

end RegularMix.Rest

namespace RegularMix
open Rest

theorem pentagon4 (θ : ℝ) : Joint (polygon 5 0 1 θ) 4 0 :=
  four_ge_five (by decide) θ

theorem heptagon4 (θ : ℝ) : Joint (polygon 7 0 1 θ) 4 0 :=
  four_ge_five (by decide) θ

theorem heptagon5 (θ : ℝ) : Joint (polygon 7 0 1 θ) 5 0 :=
  five_small (by decide) (by decide) 2 (by decide) θ

theorem heptagon8 (θ : ℝ) : Joint (polygon 7 0 1 θ) 8 0 :=
  (heptagon4 θ).add_zero (heptagon4 θ)

theorem directClaims : Pentagon4Spec ∧ Heptagon4Spec ∧ Heptagon5Spec ∧ Heptagon8Spec :=
  ⟨fun θ => ⟨area_unit (by decide) θ, pentagon4 θ⟩,
   fun θ => ⟨area_unit (by decide) θ, heptagon4 θ⟩,
   fun θ => ⟨area_unit (by decide) θ, heptagon5 θ⟩,
   fun θ => ⟨area_unit (by decide) θ, heptagon8 θ⟩⟩

end RegularMix
end
