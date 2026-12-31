import SmoothArea

/- Use a pair and a complementary zero-sum block (item 21), then
   the midpoint test of item 22. The range here is 4 and 5. -/
noncomputable section
open Set MeasureTheory FinanceSym3 OddCritical Pointwise
namespace PlanarReserve
variable {C S : Set E} {m n : ℕ} {f : Obs} {r t : ℝ}

lemma mid_tuple (hz : (0 : E) ∈ S) (hv : Convex ℝ S) (hs : ∀ x ∈ S, -x ∈ S)
    (hn : 4 ≤ n) {g : E → ℝ} (hg : BalancedTest n S g) {A : ℝ}
    (hp : ∀ x ∈ S, g x + g (-x) ≤ 2*A) :
    ∀ x ∈ S, ∀ y ∈ S, g x + g y ≤ 2*g ((1/2:ℝ) • x + (1/2:ℝ) • y) + (n:ℝ)*A := by
  obtain ⟨r,rfl⟩ : ∃ r, n = 4+r := ⟨n-4,by omega⟩
  intro x hx y hy
  let z := (1/2:ℝ) • x + (1/2:ℝ) • y
  have hz' : z ∈ S := hv hx hy (by norm_num) (by norm_num) (by norm_num)
  let t : Fin 4 → E := ![-x,-y,z,z]
  have ht (i : Fin 4) : t i ∈ S := by
    fin_cases i
    · exact hs x hx
    · exact hs y hy
    · exact hz'
    · exact hz'
  let v : Fin r → E := fun _ => 0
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
  have hb := mul_le_mul_of_nonneg_left (by linarith only [h0] : g 0 ≤ A)
    (by positivity : (0:ℝ) ≤ r)
  change g x + g y ≤ 2*g z + ((4+r:ℕ):ℝ)*A
  push_cast
  linarith only [hp x hx,hp y hy,hb,ha]

lemma pair_lower (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hsub : C ⊆ S) (hn : 4 ≤ n) (hn' : n ≤ 5) (hf : BalancedTest n S f) :
    ∀ y ∈ C, 0 ≤ f y + f (-y) + 3 * ∫ z, f z ∂uniformOn C := by
  have hU := core_nonneg hC hs hsub (by omega : 2 ≤ n) hf
  obtain ⟨m,hm,hmax,rfl⟩ : ∃ m, 2 ≤ m ∧ m ≤ 3 ∧ n = m+2 :=
    ⟨n-2,by omega,by omega,by omega⟩
  intro y hy
  have hb := uniform_repeat hC hs hm f (-(f y + f (-y))) (by
    intro u hu hz
    let v : Fin 2 → E := ![y,-y]
    have hv (i : Fin 2) : v i ∈ C := by
      fin_cases i
      · exact hy
      · exact (hs y).mp hy
    have hw (i : Fin (m+2)) : Fin.append u v i ∈ S := by
      apply hsub
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left] using hu j
      · simpa only [Fin.append_right] using hv j
    have he : ∑ i, Fin.append u v i = 0 := by
      simp [Fin.sum_univ_add,Fin.sum_univ_two,v,hz]
    have hh := hf _ hw he
    simp [Fin.sum_univ_add,Fin.sum_univ_two,v] at hh
    linarith)
  linarith only [hb,mul_le_mul_of_nonneg_right (by exact_mod_cast hmax : (m:ℝ) ≤ 3) hU]


theorem avg_pair (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hsub : C ⊆ S) (hn : 4 ≤ n) (hn' : n ≤ 5) (hf : BalancedTest n S f)
    (hr : 0 < r) (y : E) (hy : ∀ u ∈ C, y + r • u ∈ C) :
    avg C r f y + avg C r f (-y) ≤ 5*density r * ∫ z, f z ∂uniformOn C := by
  let _ := uniform_prob hC
  let U := ∫ z, f z ∂uniformOn C
  let G (z : E) := f z + f (-z) + 3*U
  have hu : 0 ≤ U := core_nonneg hC hs hsub (by omega : 2 ≤ n) hf
  have hd := avg_dom hC hr hy G (by unfold G; fun_prop) (pair_lower hC hs hsub hn hn' hf)
  have he (a : E → E) (ha : Continuous a) :
      (∫ z, G (a z) ∂uniformOn C) = (∫ z, f (a z) ∂uniformOn C) +
        (∫ z, f (-a z) ∂uniformOn C) + 3*U := by
    have hi : Integrable (fun z => f (a z)) (uniformOn C) :=
      (f.compContinuous ⟨a,ha⟩).integrable _
    have hj : Integrable (fun z => f (-a z)) (uniformOn C) :=
      (f.compContinuous ⟨_,ha.neg⟩).integrable _
    have hij : Integrable (fun z => f (a z) + f (-a z)) (uniformOn C) := hi.add hj
    unfold G
    rw [integral_add hij (integrable_const _),integral_add hi hj,integral_const,probReal_univ,
      one_smul]
  have hG : (∫ z, G z ∂uniformOn C) = U+U+3*U := by
    have h := he (fun z => z) continuous_id
    rw [uniform_flip hC hs f.continuous] at h
    exact h
  have hn : (∫ u, f (-(y+r • u)) ∂uniformOn C) = avg C r f (-y) := by
    have h := uniform_flip hC hs (g := fun u => f (-y + r • u)) (by fun_prop)
    simpa only [avg,neg_add,smul_neg] using h
  rw [he (fun z => y+r • z) (by fun_prop),hG,hn] at hd
  change avg C r f y + avg C r f (-y) + 3*U ≤ density r * (U+U+3*U) at hd
  change _ ≤ 5*density r*U
  linarith only [hd,hu]

theorem upper_by_chords (hc : IsCompact S) (hv : Convex ℝ S)
    (h₀ : (0:E) ∈ S) (hs : ∀ x ∈ S, -x ∈ S) (hn : 4 ≤ n) (hn' : n ≤ 5)
    {g : E → ℝ} (hg : Continuous g) (ht : BalancedTest n S g)
    {A : ℝ} (ha : 0 ≤ A) (hp : ∀ x ∈ S, g x + g (-x) ≤ 2*A)
    (σ : Measure E) [IsProbabilityMeasure σ] (hσ : ∀ᵐ x ∂σ, x ∈ S)
    (hz : (∫ x, x ∂σ) = 0) : (∫ x, g x ∂σ) ≤ 21*A := by
  have hm := mid_tuple h₀ hv hs hn ht hp
  have hch := chord_of_mid hv hg hm
  have h := chord_integral hc hv hσ hz hg (by positivity : 0 ≤ (n:ℝ)*A) hch
  have h₁ := hp 0 h₀
  rw [neg_zero] at h₁
  norm_num only [Nat.cast_ofNat] at h
  have hh := mul_le_mul_of_nonneg_right (by exact_mod_cast hn' : (n:ℝ) ≤ 5) ha
  linarith only [h,h₁,hh]

end PlanarReserve
