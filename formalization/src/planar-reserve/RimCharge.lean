import NoiseTriangle

/- From the half-scale estimate to a removable smoothed three-row law.
   All inequalities are on the actual bounded continuous observables. -/
noncomputable section
open Set MeasureTheory FinanceSym3 OddCritical Pointwise
namespace PlanarReserve

variable {C S Z : Set E} {f : Obs} {r a : ℝ}

theorem charge_core (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hsub : C ⊆ S) (hf : BalancedTest 3 S f) :
    (∫ x, down f x ∂uniformOn C) ≤ 8 * ∫ x, f x ∂uniformOn C := by
  have h := half_core hC hs f (fun _ hx _ hy _ hz =>
    test_three hf (hsub hx) (hsub hy) (hsub hz))
  have he := uniform_flip hC hs (g := fun x => f ((1/2:ℝ) • x)) (by fun_prop)
  simp only [down_eq,neg_div,neg_smul,← smul_neg,he,h]

theorem charge (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hsub : C ⊆ S) (hf : BalancedTest 3 S f) (hr : 0 < r) (y : E)
    (hy : ∀ u ∈ C, y+r • u ∈ C) :
    avg C r f y + 2*avg C r (down f) y ≤
      17*density r * ∫ x, f x ∂uniformOn C := by
  let _ := uniform_prob hC
  let R (u : E) := f u + 2 * down f u
  have hr0 (u : E) (hu : u ∈ C) : 0 ≤ R u := by
    have ht := hsub (down_inside hC hs hu)
    have h := test_three hf (hsub hu) ht ht (by module)
    unfold R
    rw [down_eq]
    linarith only [h]
  have h := avg_dom hC hr hy R (f.continuous.add (continuous_const.mul (down f).continuous)) hr0
  unfold R at h
  rw [integral_add (avg_int hC r f y) ((avg_int hC r (down f) y).const_mul _),
    integral_add (f.integrable _) (((down f).integrable _).const_mul _),integral_const_mul,
    integral_const_mul] at h
  have hd : 0 ≤ density r := by unfold density; positivity
  unfold avg
  linarith only [h,mul_le_mul_of_nonneg_left (charge_core hC hs hsub hf) hd]

theorem down_test (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hsub : C ⊆ S) (hf : BalancedTest 3 S f) :
    BalancedTest 3 C (down f) := by
  intro v hv he
  have h := hf (fun i => (-1/2:ℝ) • v i) (fun i => hsub (down_inside hC hs (hv i)))
    (by rw [← Finset.smul_sum,he,smul_zero])
  exact h

theorem buffer (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hsub : C ⊆ S) (hf : BalancedTest 3 S f)
    (hZ : IsConvexBody Z) (hz : ∀ x, x ∈ Z ↔ -x ∈ Z)
    (hr : 0 < r) (h : ∀ y ∈ Z, ∀ u ∈ C, y+r • u ∈ C) :
    (∫ y, avg C r f y ∂uniformOn Z) ≤ 17*density r * ∫ u, f u ∂uniformOn C := by
  let _ := uniform_prob hZ
  have hd : BalancedTest 3 Z (avgTest hC r (down f)) :=
    avg_balanced hC hs Subset.rfl (by decide : 2 ≤ 3) (down_test hC hs hsub hf)
      (l := fun x => x) h (fun _ he => he)
  have hpos : 0 ≤ ∫ y, avg C r (down f) y ∂uniformOn Z :=
    core_nonneg hZ hz Subset.rfl (by decide : 2 ≤ 3) hd
  let M := 17*density r * ∫ x, f x ∂uniformOn C
  have hi (g : Obs) : Integrable (avg C r g) (uniformOn Z) :=
    (avgTest hC r g).integrable _
  have hu : (∫ y, avg C r f y + 2*avg C r (down f) y ∂uniformOn Z) ≤
      ∫ _y, M ∂uniformOn Z :=
    integral_mono_ae ((hi f).add ((hi (down f)).const_mul _)) (integrable_const _)
      ((uniform_mem hZ).mono fun y hy => charge hC hs hsub hf hr y (h y hy))
  rw [integral_add (hi f) ((hi (down f)).const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at hu
  change _ ≤ M
  linarith only [hpos,hu]

theorem first_inside (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (ha : 1 ≤ a) (ha' : a < 2) (x : E) (hx : x ∈ a • C) :
    ∀ u ∈ C, (-1/2:ℝ) • x + slack a • u ∈ C := by
  obtain ⟨v,hv,rfl⟩ := hx
  refine add_inside hC hs (t := a/2) ?_ (by linarith) (slack_pos ha').le
    (by unfold slack; linarith)
  exact ⟨-v,(hs _).mp hv,by change (a/2) • (-v) = _; module⟩

theorem group_charge (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (ha : 1 ≤ a) (ha' : a < 2) (hf : BalancedTest 3 (a • C) f)
    (x y z : E) (hx : x ∈ a • C)
    (hy : ∀ u ∈ C, y+(5*slack a/4) • u ∈ C)
    (hz : ∀ u ∈ C, z+(5*slack a/4) • u ∈ C)
    (he : z = (-1/4:ℝ) • x - y) :
    0 ≤ f x + 34*density (slack a)*(∫ u, f u ∂uniformOn C) +
      4*(avg C (5*slack a/4) f y + avg C (5*slack a/4) f z) := by
  have hsub := core_sub hC hs ha
  have hin := first_inside hC hs ha ha' x hx
  have h₁ := first_row hC hs hsub (by decide : 2 ≤ 2) hf x hx hin (by norm_num; module)
  have h₂ := charge hC hs hsub hf (slack_pos ha') _ hin
  have h₃ := noise_triangle hC hs hsub hf (slack a) x y z hin hy hz he
  norm_num only [Nat.cast_ofNat] at h₁
  linarith only [h₁,h₂,h₃]

end PlanarReserve
