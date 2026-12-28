import BetaMoments

/- Derivative bounds for the precise tilted scalar law. In the two
exceptional regimes it is the sum at reflected arguments that matters. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

variable {d k : ℕ}

lemma total_ge (hk : d ≤ k) : 1 ≤ heightTotal d k :=
  (one_le_div₀ (by positivity : 0 < (d:ℝ)+1)).mpr
    (add_le_add_left (Nat.cast_le.mpr hk) 1)

lemma mean_spec (hk : 0 < k) (d : ℕ) : k * heightMean d k = heightTotal d k :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')

lemma mean_inside (hd : 2 ≤ d) (hk : d < k) :
    2 * heightMean d k ∈ Ioo (0:ℝ) 1 := by
  have hp : 0 < k := by omega
  have ha : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hb : (2:ℝ) < k := by exact_mod_cast hd.trans_lt hk
  unfold heightMean heightTotal
  refine ⟨by positivity, ?_⟩
  field_simp
  nlinarith

def shrink (d k : ℕ) (s : ℝ) : ℝ :=
  (d:ℝ) * (1-s)^(d-2) * ((d-1) - 2*(d*bias d k) + (d+1)*(d*bias d k)*s)

lemma shrink_cont (d k : ℕ) : Continuous (shrink d k) := by unfold shrink; fun_prop

lemma density_end (hd : 2 ≤ d) (k : ℕ) : density d k 1 = 0 := by
  simp [density,dens,zero_pow (show d-1 ≠ 0 by omega)]

lemma density_deriv (hd : 2 ≤ d) (k : ℕ) (s : ℝ) :
    HasDerivAt (density d k) (-shrink d k s) s := by
  have ha := (((hasDerivAt_id' s).const_sub 1).fun_pow (d-1)).const_mul (d:ℝ)
  have hb := ((((hasDerivAt_id' s).const_mul ((d:ℝ)+1)).sub_const 1).const_mul
    (bias d k)).const_add 1
  apply (ha.fun_mul hb).congr_deriv
  rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one, Nat.sub_sub,
    show (1-s)^(d-1) = (1-s)^(d-2)*(1-s) by
      rw [← pow_succ, show d-2+1 = d-1 by omega]]
  unfold shrink
  ring

lemma bias_rewrite (hd : 0 < d) (k : ℕ) :
    (d:ℝ) * bias d k = ((d:ℝ)+2) / k := by
  unfold bias
  rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]

lemma shrink_big (hd : 3 ≤ d) (hk : 5 ≤ k) (hdk : d < k) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    0 ≤ shrink d k s := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (5:ℝ) ≤ k := by exact_mod_cast hk
  have hdk' : (d:ℝ)+1 ≤ k := by exact_mod_cast hdk
  have hp : 0 < k := by omega
  have h0 : 2*(((d:ℝ)+2)/k) ≤ (d:ℝ)-1 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    rcases eq_or_lt_of_le hd with he|hl
    · subst d; norm_num; linarith
    · have hd4 : (4:ℝ) ≤ d := by exact_mod_cast hl
      nlinarith [mul_le_mul_of_nonneg_left hdk' (show 0 ≤ (d:ℝ)-1 by linarith)]
  rw [shrink, bias_rewrite (show 0 < d by omega)]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hs.2) _))
    (add_nonneg (sub_nonneg.mpr h0) (mul_nonneg (by positivity) hs.1))

lemma shrink_two_center (hk : 0 < k) : 0 ≤ shrink 2 k (heightMean 2 k) := by
  norm_num [shrink,bias,heightMean,heightTotal]
  field_simp
  nlinarith [sq_nonneg ((k:ℝ)-2)]

lemma shrink_two_right (hk : 0 < k) {s : ℝ} (hs : heightMean 2 k ≤ s) :
    0 ≤ shrink 2 k s := by
  apply (shrink_two_center hk).trans
  simp only [shrink, Nat.sub_self, pow_zero, mul_one]
  have he : 0 ≤ bias 2 k := by unfold bias; positivity
  exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hs
    (by positivity)) _) (by positivity)

lemma shrink_two_pair (hk : 0 < k) (s : ℝ) :
    0 ≤ shrink 2 k s + shrink 2 k (2*heightMean 2 k - s) := by
  apply (add_nonneg (shrink_two_center hk) (shrink_two_center hk)).trans_eq
  norm_num [shrink]
  ring

lemma shrink_three_right {s : ℝ} (hs : s ∈ Icc (heightMean 3 4) 1) :
    0 ≤ shrink 3 4 s := by
  have hl := hs.1
  norm_num [shrink,bias,heightMean,heightTotal] at hl ⊢
  nlinarith [hs.2]

lemma shrink_three_pair {s : ℝ} (hs : s ∈ Icc 0 (heightMean 3 4)) :
    0 ≤ shrink 3 4 s + shrink 3 4 (2*heightMean 3 4-s) := by
  norm_num [shrink,bias,heightMean,heightTotal,mem_Icc] at hs ⊢
  nlinarith [mul_nonneg hs.1 (show 0 ≤ 5/8-s by linarith [hs.2])]

lemma shrink_positive (hd : 2 ≤ d) (hk : d < k) :
    (∀ s ∈ Icc (heightMean d k) 1, 0 ≤ shrink d k s) ∧
    (∀ s ∈ Icc 0 (heightMean d k), 0 ≤ shrink d k s + shrink d k (2*heightMean d k - s)) := by
  by_cases h : d = 2
  · subst d; exact ⟨fun _ hs => shrink_two_right (by omega) hs.1,fun s _ => shrink_two_pair (by omega) s⟩
  by_cases h' : k = 4
  · have hh : d = 3 := by omega
    subst d k
    exact ⟨fun _ hs => shrink_three_right hs, fun _ hs => shrink_three_pair hs⟩
  have hs := mean_inside hd hk
  have hn {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ shrink d k t := shrink_big (show 3 ≤ d by omega) (show 5 ≤ k by omega) hk ht
  constructor
  · intro s ht
    exact hn ⟨by linarith [hs.1,ht.1],ht.2⟩
  · intro s ht
    exact add_nonneg (hn ⟨ht.1,by linarith [ht.2,hs.2]⟩)
      (hn ⟨by linarith [ht.2,hs.1], by linarith [ht.1,hs.2]⟩)

end SimplexCone
