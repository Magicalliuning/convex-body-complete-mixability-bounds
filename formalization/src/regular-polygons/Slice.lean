import Similarity
import ManyDual
import Chart
import Averages
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Measure

/-! Vertical slicing in an affine chart. The continuous arguments in the
companion package's Chart, Region and Transport are generalized here to
variable widths, origins, upper endpoints and numbers of copies. -/
noncomputable section
open Set MeasureTheory Real
namespace RegularMix.Slice
open P5 (rotate rot_zero rot_one rot_proj av av_length seg prim prim_deriv prim_sub prim_cont)

def region (D : ℝ) (w : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (0:ℝ) D ∧ p.2 ∈ Icc (-(w p.1)) (w p.1)}

variable {D : ℝ} {w : ℝ → ℝ}

lemma closed_region (D : ℝ) (hw : Continuous w) : IsClosed (region D w) := by
  have hc : Continuous (fun p : ℝ × ℝ => w p.1) := hw.comp continuous_fst
  exact (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le hc.neg continuous_snd).inter (isClosed_le continuous_snd hc))

lemma compact_region (D : ℝ) (hw : Continuous w) : IsCompact (region D w) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 0) (b := D)).bddAbove_image hw.continuousOn
  apply (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0:ℝ) D ×ˢ Icc (-M) M)).of_isClosed_subset (closed_region D hw)
  intro p hp
  have hb : w p.1 ≤ M := hM (mem_image_of_mem w hp.1)
  exact ⟨hp.1, (neg_le_neg hb).trans hp.2.1, hp.2.2.trans hb⟩

lemma pos_region (hw : Continuous w) (hint : ∃ x ∈ Ioo (0:ℝ) D, 0 < w x) :
    0 < volume (region D w) := by
  let U : Set (ℝ × ℝ) :=
    {p | p.1 ∈ Ioo (0:ℝ) D ∧ p.2 ∈ Ioo (-(w p.1)) (w p.1)}
  have hc : Continuous (fun p : ℝ × ℝ => w p.1) := hw.comp continuous_fst
  have hu : IsOpen U := (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt hc.neg continuous_snd).inter (isOpen_lt continuous_snd hc))
  obtain ⟨x,hx,hp⟩ := hint
  have hn : U.Nonempty := ⟨(x,0), hx, neg_neg_of_pos hp, hp⟩
  have hsub : U ⊆ region D w :=
    fun _ h => ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
  exact (hu.measure_pos volume hn).trans_le (measure_mono hsub)

def vertical (w : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  av (fun y => F (x,y)) (-(w x)) (w x)

lemma vertical_cont {F : ℝ × ℝ → ℝ} (hw : Continuous w) (hF : Continuous F) :
    Continuous (vertical w F) := by
  unfold vertical av seg
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

private lemma vertical_formula {F : ℝ × ℝ → ℝ} (x : ℝ) (h : 0 ≤ w x) :
    (∫ y in Icc (-(w x)) (w x), F (x,y)) = 2*(w x*vertical w F x) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show -(w x) ≤ w x by linarith),
    ← av_length (fun y => F (x,y))]
  unfold vertical
  ring

lemma integral_region {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    (hw : Continuous w) (hn : ∀ x ∈ Icc (0:ℝ) D, 0 ≤ w x) (hd : 0 ≤ D) :
    (∫ p in region D w, F p) = 2 * ∫ x in (0:ℝ)..D, w x * vertical w F x := by
  have hs := (closed_region D hw).measurableSet
  have hi : Integrable ((region D w).indicator F) (volume.prod volume) :=
    (integrable_indicator_iff hs).mpr
      (hF.continuousOn.integrableOn_compact (compact_region D hw))
  rw [← integral_indicator hs, Measure.volume_eq_prod, integral_prod _ hi,
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hd,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ Icc (0:ℝ) D
  · rw [Set.indicator_of_mem hx, ← vertical_formula x (hn x hx),
      ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    simp only [region, Set.indicator, Set.mem_ofPred_eq, hx, true_and]
  · rw [Set.indicator_of_notMem hx]
    simp only [region, Set.indicator, Set.mem_ofPred_eq, hx, false_and, if_false, integral_zero]

def chart (θ L H : ℝ) (p : ℝ × ℝ) : E := rotate (θ-π) (L*p.1-1) (H*p.2)
lemma chart_cont (θ L H : ℝ) : Continuous (chart θ L H) := by
  unfold chart rotate; fun_prop

lemma chart_sides (k : ℕ) (θ L H : ℝ) (p : ℝ × ℝ) :
    chart θ L H p ∈ polygon k 0 1 θ ↔ ∀ j : Fin k,
      (L*p.1-1)*cos (angle k π j) + H*p.2*sin (angle k π j) ≤ 1 := by
  unfold polygon chart
  rw [Set.mem_ofPred_eq]
  apply forall_congr'
  intro j
  have he : angle k θ j = (θ-π) + angle k π j := by unfold angle; ring
  change (rotate _ _ _ 0 - 0)*_ + (rotate _ _ _ 1 - 0)*_ ≤ _ ↔ _
  rw [sub_zero, sub_zero, he, rot_proj]

variable {L H : ℝ}

def lin (θ : ℝ) (L_pos : 0 < L) (H_pos : 0 < H) : (ℝ × ℝ) ≃ₗ[ℝ] E where
  toFun w := rotate (θ-Real.pi) (L*w.1) (H*w.2)
  invFun p := ((p 0*cos (θ-Real.pi) + p 1*sin (θ-Real.pi))/L,
    (-p 0*sin (θ-Real.pi) + p 1*cos (θ-Real.pi))/H)
  left_inv := by
    intro w
    apply Prod.ext
    · dsimp only
      rw [rot_zero, rot_one]
      apply (div_eq_iff L_pos.ne').mpr
      linear_combination (L*w.1)*Real.sin_sq_add_cos_sq (θ-Real.pi)
    · dsimp only
      rw [rot_zero, rot_one]
      apply (div_eq_iff H_pos.ne').mpr
      linear_combination (H*w.2)*Real.sin_sq_add_cos_sq (θ-Real.pi)
  right_inv := by
    intro p
    ext j
    fin_cases j
    · change rotate _ _ _ 0 = p 0
      rw [rot_zero, mul_div_cancel₀ _ L_pos.ne', mul_div_cancel₀ _ H_pos.ne']
      linear_combination p 0 * Real.sin_sq_add_cos_sq (θ-Real.pi)
    · change rotate _ _ _ 1 = p 1
      rw [rot_one, mul_div_cancel₀ _ L_pos.ne', mul_div_cancel₀ _ H_pos.ne']
      linear_combination p 1 * Real.sin_sq_add_cos_sq (θ-Real.pi)
  map_add' := by
    intro p q
    ext j
    fin_cases j <;> simp [rotate] <;> ring
  map_smul' := by
    intro r p
    ext j
    fin_cases j <;> simp [rotate] <;> ring

lemma chart_vol (θ : ℝ) (hL : 0 < L) (hH : 0 < H) :
    ∃ s : ENNReal, (volume : Measure (ℝ × ℝ)).map (chart θ L H) = s • volume := by
  let e := (lin θ hL hH).toContinuousLinearEquiv
  let b := rotate (θ-π) (-1) 0
  have he : chart θ L H = (fun y => y+b) ∘ e := by
    funext p
    change rotate _ _ _ = rotate (θ-π) (L*p.1) (H*p.2) + b
    ext i; fin_cases i <;> simp [b,rotate] <;> ring
  rw [he]
  have hp : Filter.Tendsto e (Filter.cocompact (ℝ × ℝ)) (Filter.cocompact E) := by
    intro s hs
    obtain ⟨C,hC,hsub⟩ := Filter.mem_cocompact.mp hs
    refine Filter.mem_cocompact.mpr ⟨e.symm '' C, hC.image e.symm.continuous, ?_⟩
    intro x hx
    apply hsub
    intro he
    exact hx ⟨e x, he, e.symm_apply_apply x⟩
  let _ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let _ : ((volume : Measure (ℝ × ℝ)).map e).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map volume e.toLinearEquiv.toAddEquiv.toAddMonoidHom
      e.continuous e.surjective hp
  let k : ENNReal := ↑(((volume : Measure (ℝ × ℝ)).map e).addHaarScalarFactor volume)
  have hl : (volume : Measure (ℝ × ℝ)).map e = k • volume :=
    Measure.isAddLeftInvariant_eq_smul ((volume : Measure (ℝ × ℝ)).map e) volume
  have ht := measurePreserving_add_right (volume : Measure E) b
  refine ⟨k, ?_⟩
  rw [← Measure.map_map ht.measurable e.continuous.measurable, hl, Measure.map_smul, ht.map_eq]

lemma chart_sum (θ L H : ℝ) {m : ℝ} (hm : L*m = 1) {n : ℕ} (x y : Fin n → ℝ)
    (hx : ∑ i, x i = n*m) (hy : ∑ i, y i = 0) :
    ∑ i, chart θ L H (x i,y i) = 0 := by
  have he : ∑ i, (L*x i - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hx, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination (n:ℝ) * hm
  have hv : ∑ i, H*y i = 0 := by rw [← Finset.mul_sum, hy, mul_zero]
  ext i
  fin_cases i <;> simp [chart, rotate, Finset.sum_add_distrib,
    ← Finset.sum_mul, hv, he]

def Test (n : ℕ) (D m : ℝ) (w : ℝ → ℝ) (F : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y : Fin n → ℝ, (∀ i, (x i,y i) ∈ region D w) →
    ∑ i, x i = (n:ℝ)*m → ∑ i, y i = 0 → 0 ≤ ∑ i, F (x i, y i)

theorem of_test {k n : ℕ} [NeZero n] (hk : 3 ≤ k) (θ : ℝ)
    (hL : 0 < L) (hH : 0 < H) {m : ℝ} (hm : L*m = 1)
    (hw : Continuous w) (hn : ∀ x ∈ Icc (0:ℝ) D, 0 ≤ w x)
    (hi : ∃ x ∈ Ioo (0:ℝ) D, 0 < w x)
    (hg : ∀ p, chart θ L H p ∈ polygon k 0 1 θ ↔ p ∈ region D w)
    (ht : ∀ F : ℝ × ℝ → ℝ, Continuous F → Test n D m w F →
      0 ≤ ∫ x in (0:ℝ)..D, w x * vertical w F x) :
    Joint (polygon k 0 1 θ) n 0 := by
  have hd : 0 ≤ D := by obtain ⟨_,⟨ha,hb⟩,_⟩ := hi; exact (ha.trans hb).le
  have he := Rest.map_area volume (polygon_measurable ..) (pos_region hw hi)
    (compact_region D hw).measure_lt_top _ (chart_cont θ L H).measurable
    (show chart θ L H ⁻¹' polygon k 0 1 θ = region D w from Set.ext hg) (chart_vol θ hL hH)
  apply Many.joint_of_test (Rest.compact_unit hk θ) (Rest.area_unit hk θ)
  intro f hf
  rw [← he, integral_map (chart_cont θ L H).measurable.aemeasurable
    f.continuous.aestronglyMeasurable, integral_smul_measure, smul_eq_mul]
  apply mul_nonneg ENNReal.toReal_nonneg
  have hc : Continuous (fun x => f (chart θ L H x)) := f.continuous.comp (chart_cont θ L H)
  rw [integral_region hc hw hn hd]
  apply mul_nonneg (by norm_num)
  apply ht _ hc
  intro x y hxy hx hy
  exact hf (fun i => chart θ L H (x i,y i)) (fun i => (hg _).mpr (hxy i))
    (chart_sum θ L H hm x y hx hy)

lemma affine_int {f : ℝ → ℝ} (hf : Continuous f)
    (p q α β : ℝ) :
    (∫ x in p..q, (α*x + β)*f x) =
    (α*q + β)*prim f q - (α*p + β)*prim f p -
      α*(prim (prim f) q - prim (prim f) p) := by
  have d (x : ℝ) : HasDerivAt (fun y => α*y+β) α x := by
    simpa using (((hasDerivAt_id' x).const_mul α).add_const β)
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (u' := fun _ => α)
    (v := prim f) (fun x _ => d x) (fun x _ => prim_deriv hf x)
    intervalIntegrable_const (hf.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, prim_sub (prim_cont hf)]

end RegularMix.Slice
end
