import SmoothedTests

/-! At the critical count in odd dimension, every place can be filled by
opposite pairs. This is the even-margin argument, here used directly on
bounded continuous tests. -/
noncomputable section
open Set MeasureTheory FinanceSym3
namespace OddCritical

variable {d n : ℕ} {C S : Set (Point d)}

/-- Repeating the two opposite points suffices, without any regularity of f. -/
lemma pair_nonneg (hn : Even n) (hn' : 0 < n) {f : Point d → ℝ}
    (hf : BalancedTest n S f) (y : Point d) (hy : y ∈ S) (hy' : -y ∈ S) :
    0 ≤ f y + f (-y) := by
  obtain ⟨r,rfl⟩ := hn
  let u : Fin r → Point d := fun _ => y
  let v : Fin r → Point d := fun _ => -y
  have hm (i : Fin (r+r)) : Fin.append u v i ∈ S := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left,u] using hy
    · simpa only [Fin.append_right,v] using hy'
  have hz : ∑ i, Fin.append u v i = 0 := by
    simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,u,v,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_neg,add_neg_cancel]
  have h := hf _ hm hz
  have hr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  apply nonneg_of_mul_nonneg_right _ hr
  simpa only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,u,v,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add] using h

/-- Only the even part of f is compared with volume. -/
lemma smooth_pair (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hd : 3 ≤ d) (ho : Odd d) {f : Test d} (hf : BalancedTest (d+1) (outer C) f)
    (x : Point d) (hx : x ∈ outer C) :
    smooth C d f x + smooth C d f (-x) ≤ 2 * (2^d * ∫ z, f z ∂uniformOn C) := by
  let _ := uniform_prob hC
  let μ := uniformOn C
  let G (y : Point d) := f y + f (-y)
  have hp (y : Point d) (hy : y ∈ C) : 0 ≤ G y :=
    pair_nonneg ho.add_one (Nat.succ_pos _) hf y
      (core_sub hC hs hy) (core_sub hC hs ((hs y).mp hy))
  have hb := shift_bound hC hs hd hx G (by unfold G; fun_prop) hp
  have hi (a : Point d → Point d) (ha : Continuous a) : Integrable (fun y => f (a y)) μ :=
    (f.compContinuous ⟨a,ha⟩).integrable μ
  have hh (a : Point d → Point d) (ha : Continuous a) :
      (∫ y, G (a y) ∂μ) = (∫ y, f (a y) ∂μ) + (∫ y, f (-a y) ∂μ) :=
    integral_add (hi a ha) (hi (fun y => -a y) ha.neg)
  have hG : (∫ y, G y ∂μ) = (∫ y, f y ∂μ) + (∫ y, f y ∂μ) := by
    have h := hh (fun y => y) continuous_id
    rw [uniform_flip hC hs f.continuous] at h
    exact h
  have hr : (∫ y, f (-shift d x y) ∂μ) = smooth C d f (-x) := by
    have ht := uniform_flip hC hs (show Continuous (fun u => f (shift d (-x) u)) by
      unfold shift; fun_prop)
    have he (u : Point d) : shift d (-x) (-u) = -shift d x u := by
      unfold shift
      module
    simp only [he] at ht
    exact ht
  rw [hh (shift d x) (by unfold shift; fun_prop),hr,hG] at hb
  rw [mul_left_comm, two_mul (∫ z, f z ∂uniformOn C)]
  exact hb

/-- At the midpoint the four essential entries balance. Each additional
zero contributes at most A, including the case of no additional entries. -/
lemma mid_tuple (hz : (0 : Point d) ∈ S) (hv : Convex ℝ S) (hs : ∀ x ∈ S, -x ∈ S)
    (hn : 4 ≤ n) {g : Point d → ℝ} (hg : BalancedTest n S g) {A : ℝ}
    (hp : ∀ x ∈ S, g x + g (-x) ≤ 2*A) :
    ∀ x ∈ S, ∀ y ∈ S, g x + g y ≤ 2*g ((1/2:ℝ) • x + (1/2:ℝ) • y) + (n:ℝ)*A := by
  obtain ⟨r,rfl⟩ : ∃ r, n = 4+r := ⟨n-4,by omega⟩
  intro x hx y hy
  let z := (1/2:ℝ) • x + (1/2:ℝ) • y
  have hz' : z ∈ S := hv hx hy (by norm_num) (by norm_num) (by norm_num)
  let t : Fin 4 → Point d := ![-x,-y,z,z]
  have ht (i : Fin 4) : t i ∈ S := by
    fin_cases i
    · exact hs x hx
    · exact hs y hy
    · exact hz'
    · exact hz'
  let v : Fin r → Point d := fun _ => 0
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

end OddCritical
