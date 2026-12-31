import SmoothedTests

/-! Control the mean against an arbitrary centred probability by the mean
against the core. Only the window of lengths 5 through 9 is needed. -/
noncomputable section
open Set MeasureTheory FinanceSym3
namespace Reserve4

variable {C : Set Point} {n k : ℕ} {f : Test}

/-- Reflection cancels the odd part after smoothing. The nonnegative
observable f(y)+f(-y)+7U costs at most 16 times its core integral. -/
lemma smooth_pair (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hn : 5 ≤ n) (hn' : n ≤ 9) (hk : 4 ≤ k) (hf : BalancedTest n (outer C) f)
    (x : Point) (hx : x ∈ outer C) :
    smooth C k f x + smooth C k f (-x) ≤ 144 * ∫ z, f z ∂uniformOn C := by
  let _ := uniform_prob hC
  let μ := uniformOn C
  let U := ∫ z, f z ∂μ
  let G (y : Point) := f y + f (-y) + 7 * U
  have hU : 0 ≤ U := core_nonneg hC hs (by omega : 2 ≤ n) hf
  have hd := shift_bound hC hs hk hx G (by unfold G; fun_prop)
    (pair_lower hC hs hn hn' hf)
  have hi (a : Point → Point) (ha : Continuous a) : Integrable (fun y => f (a y)) μ :=
    (f.compContinuous ⟨a,ha⟩).integrable μ
  have hh (a : Point → Point) (ha : Continuous a) :
      (∫ y, G (a y) ∂μ) = (∫ y, f (a y) ∂μ) + (∫ y, f (-a y) ∂μ) + 7 * U := by
    have hj := hi (fun y => -a y) ha.neg
    have hsum : Integrable (fun y => f (a y) + f (-a y)) μ := (hi a ha).add hj
    unfold G
    rw [integral_add hsum (integrable_const _),
      integral_add (hi a ha) hj,integral_const,probReal_univ,one_smul]
  have hG : (∫ y, G y ∂μ) = U + U + 7 * U := by
    have h := hh (fun y => y) continuous_id
    rw [uniform_flip hC hs f.continuous] at h
    exact h
  have hr : (∫ y, f (-shift k x y) ∂μ) = smooth C k f (-x) := by
    have ht := uniform_flip hC hs (show Continuous (fun u => f (shift k (-x) u)) by
      unfold shift; fun_prop)
    have he (u : Point) : shift k (-x) (-u) = -shift k x u := by
      unfold shift
      module
    simp only [he] at ht
    exact ht
  rw [hh (shift k x) (by unfold shift; fun_prop),hr,hG] at hd
  change smooth C k f x + smooth C k f (-x) + 7*U ≤ 16*(U+U+7*U) at hd
  change _ ≤ 144 * U
  linarith only [hd,hU]

/-- For the midpoint of a chord, use two copies of the midpoint and the
reflections of both endpoints. All extra places are filled by zeros. -/
private lemma mid_tuple {S : Set Point} (hz : (0:Point) ∈ S)
    (hv : Convex ℝ S) (hs : ∀ x ∈ S, -x ∈ S)
    (hn : 5 ≤ n) (hn' : n ≤ 9)
    {g : Point → ℝ} (hg : BalancedTest n S g) {U : ℝ} (hu : 0 ≤ U)
    (hp : ∀ x ∈ S, g x + g (-x) ≤ 144*U) :
    ∀ x ∈ S, ∀ y ∈ S, g x + g y ≤ 2*g ((1/2:ℝ) • x + (1/2:ℝ) • y) + 648*U := by
  obtain ⟨r,hr,rfl⟩ : ∃ r, r ≤ 5 ∧ n = 4+r := ⟨n-4,by omega,by omega⟩
  intro x hx y hy
  let z := (1/2:ℝ) • x + (1/2:ℝ) • y
  have hz' : z ∈ S := hv hx hy (by norm_num) (by norm_num) (by norm_num)
  let t : Fin 4 → Point := ![-x,-y,z,z]
  have ht (i : Fin 4) : t i ∈ S := by
    fin_cases i
    · exact hs x hx
    · exact hs y hy
    · exact hz'
    · exact hz'
  let v : Fin r → Point := fun _ => 0
  have hv' (i : Fin (4+r)) : Fin.append t v i ∈ S := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using ht j
    · simpa only [Fin.append_right,v] using hz
  have he : ∑ i, Fin.append t v i = 0 := by
    simp [Fin.sum_univ_add,Fin.sum_univ_succ,t,v,z]
    module
  have ha := hg _ hv' he
  simp [Fin.sum_univ_add,Fin.sum_univ_succ,t,v] at ha
  have h0 := hp 0 hz
  rw [neg_zero] at h0
  have hb : (r:ℝ)*g 0 ≤ 5*(72*U) :=
    (mul_le_mul_of_nonneg_left (by linarith only [h0] : g 0 ≤ 72*U)
      (by positivity : (0:ℝ) ≤ r)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hr : (r:ℝ) ≤ 5) (by positivity))
  change g x + g y ≤ 2*g z + 648*U
  linarith only [hp x hx,hp y hy,hb,ha]

/-- Only a support condition and a first moment are used on the external law. -/
theorem reserve_bound (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (σ : Measure Point) [IsProbabilityMeasure σ] (hσ : ∀ᵐ x ∂σ, x ∈ outer C)
    (hz : (∫ x, x ∂σ) = 0) (hn : 5 ≤ n) (hn' : n ≤ 9) (hf : BalancedTest n (outer C) f) :
    0 ≤ (∫ x, f x ∂σ) + 375000 * ∫ y, f y ∂uniformOn C := by
  obtain ⟨k,hk,hk',rfl⟩ : ∃ k, 4 ≤ k ∧ k ≤ 8 ∧ n = k+1 :=
    ⟨n-1,by omega,by omega,by omega⟩
  let U := ∫ y, f y ∂uniformOn C
  let g := smooth C k f
  have hu : 0 ≤ U := core_nonneg hC hs (by omega : 2 ≤ k+1) hf
  have h0 := core_sub hC hs (core_zero hC hs)
  have hc : IsCompact (outer C) := hC.1.smul _
  have hv : Convex ℝ (outer C) := hC.2.1.smul _
  have hp : ∀ x ∈ outer C, g x + g (-x) ≤ 144*U := smooth_pair hC hs hn hn' hk hf
  have hg : Continuous g := smooth_cont hC k f
  have ht := smooth_balanced hC hs hk (by omega : 2 ≤ k+1) hf
  have hm := mid_tuple h0 hv (fun _ hx => outer_neg hs hx) hn hn' ht hu hp
  have hch := chord_of_mid hv hg hm
  have he := chord_integral hc hv hσ hz hg (by positivity : 0 ≤ 648*U) hch
  have hg0 := hp 0 h0
  rw [neg_zero] at hg0
  have hgb : (∫ x, g x ∂σ) ≤ 3960*U := by linarith only [he,hg0]
  have hgint := compact_integrable hc hσ hg
  have hfg : 0 ≤ ∫ x, f x + (k:ℝ)*g x ∂σ :=
    integral_nonneg_of_ae (hσ.mono fun x hx => first_row hC hs hk hf x hx)
  rw [integral_add (f.integrable σ) (hgint.const_mul _),integral_const_mul] at hfg
  have hcost : (k:ℝ) * (∫ x, g x ∂σ) ≤ 8*(3960*U) :=
    (mul_le_mul_of_nonneg_left hgb (by positivity : (0:ℝ) ≤ k)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk' : (k:ℝ) ≤ 8) (by positivity))
  change 0 ≤ _ + 375000 * U
  linarith only [hfg,hcost,hu]

end Reserve4
