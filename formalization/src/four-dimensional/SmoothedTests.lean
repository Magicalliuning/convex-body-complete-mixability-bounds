import ShiftedCore

/-! Integrating the tuple inequalities against the symmetric body's old
all-count couplings. There are no hypotheses on the perturbation in this file. -/
noncomputable section
open Set MeasureTheory FinanceSym3
namespace Reserve4

variable {C : Set Point} {m n k : ℕ}

/-- Each row may have a different bounded continuous observable. -/
lemma uniform_rows (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hm : 2 ≤ m) (w : Fin m → Test) (b : ℝ)
    (h : ∀ u : Fin m → Point, (∀ i, u i ∈ C) → ∑ i, u i = 0 → b ≤ ∑ i, w i (u i)) :
    b ≤ ∑ i, ∫ y, w i y ∂uniformOn C := by
  obtain ⟨π,hπ,hmap,hz⟩ := FinanceSharp.all_counts hC hs m hm
  have hsupp : ∀ᵐ u ∂π, ∀ i, u i ∈ C := by
    apply ae_all_iff.mpr
    intro i
    have hi : ∀ᵐ y ∂π.map (fun u => u i), y ∈ C := by rw [hmap]; exact uniform_mem hC
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hi
  have hi (i : Fin m) : Integrable (fun u : Fin m → Point => w i (u i)) π :=
    ((w i).compContinuous ⟨_, continuous_apply i⟩).integrable π
  have hu (i : Fin m) : (∫ u, w i (u i) ∂π) = ∫ y, w i y ∂uniformOn C := by
    rw [← hmap i,integral_map (measurable_pi_apply i).aemeasurable
      (w i).continuous.aestronglyMeasurable]
  have hb : (∫ _, b ∂π) ≤ ∫ u, ∑ i, w i (u i) ∂π :=
    integral_mono_ae (integrable_const _) (integrable_finsetSum _ (fun i _ => hi i))
      ((hsupp.and hz).mono fun u hu' => h u hu'.1 hu'.2)
  rw [integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun i _ => hi i)] at hb
  simpa only [hu] using hb

lemma uniform_repeat (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hm : 2 ≤ m) (f : Test) (b : ℝ)
    (h : ∀ u : Fin m → Point, (∀ i, u i ∈ C) → ∑ i, u i = 0 → b ≤ ∑ i, f (u i)) :
    b ≤ m * ∫ y, f y ∂uniformOn C := by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    uniform_rows hC hs hm (fun _ => f) b h

lemma core_nonneg (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hn : 2 ≤ n) {f : Test} (hf : BalancedTest n (outer C) f) :
    0 ≤ ∫ y, f y ∂uniformOn C := by
  have h := uniform_repeat hC hs hn f 0 (fun u hu hz =>
    hf u (fun i => core_sub hC hs (hu i)) hz)
  exact nonneg_of_mul_nonneg_right h (by exact_mod_cast (show 0 < n by omega))

/-- Fill all but a pair with a zero-sum block of the original uniform law.
This works for odd as well as even counts. -/
lemma pair_lower (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hn : 5 ≤ n) (hn' : n ≤ 9) {f : Test} (hf : BalancedTest n (outer C) f) :
    ∀ y ∈ C, 0 ≤ f y + f (-y) + 7 * ∫ z, f z ∂uniformOn C := by
  have hU := core_nonneg hC hs (by omega : 2 ≤ n) hf
  obtain ⟨m,hm,hmax,rfl⟩ : ∃ m, 2 ≤ m ∧ m ≤ 7 ∧ n = m+2 :=
    ⟨n-2,by omega,by omega,by omega⟩
  intro y hy
  have hb := uniform_repeat hC hs hm f (-(f y + f (-y))) (by
    intro u hu hz
    let v : Fin 2 → Point := ![y,-y]
    have hv (i : Fin 2) : v i ∈ C := by
      fin_cases i
      · exact hy
      · exact (hs y).mp hy
    have hw (i : Fin (m+2)) : Fin.append u v i ∈ outer C := by
      apply core_sub hC hs
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left] using hu j
      · simpa only [Fin.append_right] using hv j
    have he : ∑ i, Fin.append u v i = 0 := by
      simp [Fin.sum_univ_add,Fin.sum_univ_two,v,hz]
    have hh := hf _ hw he
    simp [Fin.sum_univ_add,Fin.sum_univ_two,v] at hh
    linarith)
  linarith only [hb,mul_le_mul_of_nonneg_right (by exact_mod_cast hmax : (m:ℝ) ≤ 7) hU]

def smooth (C : Set Point) (k : ℕ) (f : Test) (x : Point) :=
  ∫ u, f (shift k x u) ∂uniformOn C

lemma smooth_cont (hC : IsConvexBody C) (k : ℕ) (f : Test) :
    Continuous (smooth C k f) := by
  let _ := uniform_prob hC
  apply continuous_of_dominated (bound := fun _ => ‖f‖)
  · intro x
    exact (show Continuous (fun u => f (shift k x u)) by unfold shift; fun_prop).aestronglyMeasurable
  · exact fun x => Filter.Eventually.of_forall (fun u => f.norm_coe_le_norm _)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall (fun u => by unfold shift; fun_prop)

def rowTest (k : ℕ) (f : Test) (x : Point) : Test :=
  f.compContinuous ⟨shift k x, by unfold shift; fun_prop⟩

/-- A fixed external point and k shifted partners. -/
lemma first_row (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hk : 4 ≤ k) {f : Test} (hf : BalancedTest (k+1) (outer C) f)
    (x : Point) (hx : x ∈ outer C) :
    0 ≤ f x + k * smooth C k f x := by
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hb := uniform_repeat hC hs (by omega : 2 ≤ k) (rowTest k f x) (-f x) (by
    intro u hu hz
    let y : Fin (k+1) → Point := Fin.cons x (fun i => shift k x (u i))
    have hy (i : Fin (k+1)) : y i ∈ outer C := by
      refine Fin.cases hx (fun j => ?_) i
      simpa only [y,Fin.cons_succ] using core_sub hC hs (shift_mem hC hs hk hx (hu j))
    have he : ∑ i, y i = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [y,Fin.cons_zero,Fin.cons_succ,shift,Finset.sum_add_distrib,
        ← Finset.smul_sum,hz,smul_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        zero_add]
      rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,neg_mul,inv_mul_cancel₀ hk0,neg_smul,
        one_smul,add_neg_cancel]
    have hw := hf y hy he
    rw [Fin.sum_univ_succ] at hw
    simp only [y,Fin.cons_zero,Fin.cons_succ] at hw
    exact neg_le_iff_add_nonneg'.mpr hw)
  exact neg_le_iff_add_nonneg'.mp hb

/-- Smooth a whole zero-sum tuple with one common balanced noise law. -/
lemma smooth_balanced (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hk : 4 ≤ k) (hn : 2 ≤ n) {f : Test} (hf : BalancedTest n (outer C) f) :
    BalancedTest n (outer C) (smooth C k f) := by
  intro x hx hz
  apply uniform_rows hC hs hn (fun i => rowTest k f (x i)) 0
  intro u hu hu0
  apply hf (fun i => shift k (x i) (u i))
    (fun i => core_sub hC hs (shift_mem hC hs hk (hx i) (hu i)))
  simp only [shift,Finset.sum_add_distrib,← Finset.smul_sum,hz,hu0,smul_zero,zero_add]

end Reserve4
