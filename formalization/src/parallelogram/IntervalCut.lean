import TentBounds

noncomputable section
open MeasureTheory Set CentralInterval SquareFan
namespace ParaShell

variable {p r : ℝ} {f g : ℝ → ℝ}

lemma U_shift (hr : 0 < r) (p : ℝ) (g : ℝ → ℝ) :
    r * U (fun x => g (pos p r x)) = (∫ x in (-p-r)..(-p+r), g x)/2 := by
  rw [U_mass]
  have h := intervalIntegral.integral_comp_mul_left (a := (-1:ℝ)) (b := 1)
    (fun y => g (-p+y)) hr.ne'
  rw [intervalIntegral.integral_comp_add_left,smul_eq_mul,mul_one,mul_neg_one,
    ← sub_eq_add_neg] at h
  unfold pos
  rw [h,← mul_div_assoc,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

lemma U_cap (hr : 0 < r) (hh : |p| + r ≤ 1) (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ x ∈ J, f x ≤ r * g (pos p r x))
    (h₂ : ∀ y ∈ J, ((y ≤ -p-r ∧ -1 < -p-r) ∨ (-p+r ≤ y ∧ -p+r < 1)) → 0 ≤ g y) :
    U f ≤ U g := by
  have h := abs_le.mp (show |p| ≤ 1-r by linarith)
  have hl : -1 ≤ -p-r := by linarith
  have hu : -p+r ≤ 1 := by linarith
  have h₃ : 0 ≤ ∫ y in (-1:ℝ)..(-p-r), g y := by
    rcases hl.eq_or_lt with he|he
    · rw [← he,intervalIntegral.integral_same]
    apply intervalIntegral.integral_nonneg hl
    intro y hy
    exact h₂ y ⟨hy.1,by linarith [hy.2]⟩ (.inl ⟨hy.2,he⟩)
  have h₄ : 0 ≤ ∫ y in (-p+r)..1, g y := by
    rcases hu.eq_or_lt with he|he
    · rw [he,intervalIntegral.integral_same]
    apply intervalIntegral.integral_nonneg hu
    intro y hy
    exact h₂ y ⟨by linarith [hy.1],hy.2⟩ (.inr ⟨hy.1,he⟩)
  refine (U_mono hf (g := fun x => r * g (pos p r x)) (by unfold pos; fun_prop) h₁).trans ?_
  rw [U_mul,U_shift hr,U_mass]
  linarith only [h₃,h₄,intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (-1) (-p-r)) (hg.intervalIntegrable _ (-p+r)),
    intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (-1) (-p+r)) (hg.intervalIntegrable _ 1)]

lemma U_small (hr : 0 < r) (hh : |p| + r ≤ 1) (hf : Continuous f)
    (h : ∀ x ∈ J, 0 ≤ f x) :
    r * U (fun x => f (pos p r x)) ≤ U f := by
  rw [← U_mul]
  apply U_cap hr hh _ hf (fun _ _ => le_rfl) (fun x hx _ => h x hx)
  unfold pos
  fun_prop

def B (p : ℝ) (f : ℝ → ℝ) := U (fun u => tent p u * f (loc p u))
def L (p : ℝ) (f : ℝ → ℝ) := U (fun x => ell p x * f x)
def R (p : ℝ) (f : ℝ → ℝ) := B p f - L p f

lemma tent_cont (p : ℝ) : Continuous (tent p) := by unfold tent; fun_prop
lemma loc_cont (p : ℝ) : Continuous (loc p) := by unfold loc pos; fun_prop
lemma ell_cont (p : ℝ) : Continuous (ell p) := by unfold ell; fun_prop

lemma B_le (hp : |p| ≤ 11/20) (hf : Continuous f) (hg : Continuous g)
    (hg0 : ∀ x ∈ J, 0 ≤ g x) (h : ∀ x ∈ J, f x ≤ g x) :
    B p f ≤ 13/5 * U g := by
  rw [B,← U_mul]
  refine U_cap (width_pos hp) (by unfold width; linarith)
    ((tent_cont p).mul (hf.comp (loc_cont p))) (by fun_prop) ?_ ?_
  · intro u hu
    change tent p u * f (loc p u) ≤ width p * (13/5 * g (loc p u))
    rw [← mul_assoc]
    have hi := loc_mem hp hu
    exact (mul_le_mul_of_nonneg_left (h _ hi) (tent_pos hp hu)).trans
      (mul_le_mul_of_nonneg_right (tent_cap hp u) (hg0 _ hi))
  · intro x hx _
    exact mul_nonneg (by norm_num) (hg0 _ hx)

lemma R_top (hp : |p| ≤ 11/20) (hf : Continuous f) (h : ∀ x ∈ J, 0 ≤ f x) :
    R p f ≤ 7/10 * U f := by
  have hc := ell_cont p
  rw [R,sub_le_iff_le_add, B,L,← U_mul,
    ← U_add (f := fun x => 7/10 * f x) (g := fun x => ell p x * f x)
      (by fun_prop) (by fun_prop)]
  refine U_cap (width_pos hp) (by unfold width; linarith)
    ((tent_cont p).mul (hf.comp (loc_cont p))) (by fun_prop) ?_ ?_
  · intro u hu
    change tent p u * f (loc p u) ≤ width p * (7/10 * f (loc p u) + ell p (loc p u) * f (loc p u))
    linarith only [mul_le_mul_of_nonneg_right (tent_top hp u) (h _ (loc_mem hp hu))]
  · intro x hx _
    linarith only [mul_nonneg (show 0 ≤ 7/10 + ell p x by linarith [ell_pos hp hx]) (h x hx)]

lemma R_bot (hp : |p| ≤ 11/20) (hf : Continuous f) (h : ∀ x ∈ J, 0 ≤ f x) :
    -(6/5) * U f ≤ R p f := by
  rw [R,B,L]
  have hc := ell_cont p
  have h₁ : U (fun u => -(tent p u * f (loc p u))) ≤
      U (fun x => 6/5 * f x - ell p x * f x) := by
    refine U_cap (width_pos hp) (by unfold width; linarith)
      ((tent_cont p).mul (hf.comp (loc_cont p))).neg (by fun_prop) ?_ ?_
    · intro u hu
      change -(tent p u * f (loc p u)) ≤ width p * (6/5 * f (loc p u) - ell p (loc p u) * f (loc p u))
      linarith only [mul_le_mul_of_nonneg_right (tent_bot hp hu) (h _ (loc_mem hp hu))]
    · intro x hx he
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (ell_out hp he) (h x hx))
  rw [U_neg,U_sub (f := fun x => 6/5 * f x) (g := fun x => ell p x * f x)
    (by fun_prop) (by fun_prop), U_mul] at h₁
  linarith only [h₁]

end ParaShell
