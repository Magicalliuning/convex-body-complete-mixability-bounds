import PentagonWinding

/-! Subdivision and integration along the directed boundary. An admissible
edge functional need not come from a continuous one-form. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table

def PathLaw (F : E → E → ℝ) : Prop :=
  (∀ a b, F b a = - F a b) ∧
  ∀ a b z, z ∈ segment ℝ a b → F a b = F a z + F z b

lemma edge_rev (x a b : E) : edge x b a = -edge x a b := by
  unfold edge turn
  rw [det_swap, sign_neg]
  by_cases h : a 0 - x 0 < 0 ↔ b 0 - x 0 < 0
  · rw [if_pos h.symm,if_pos h,neg_zero]
  · rw [if_neg (mt Iff.symm h),if_neg h]

private lemma turn_add {a b t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (r : ℝ) :
    turn a b r = turn a ((1-t)*a+t*b) r + turn ((1-t)*a+t*b) b r := by
  have h₀ := ht.1
  have h₁ := sub_nonneg.mpr ht.2
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · have h : (1-t)*a+t*b < 0 := by
      rcases h₀.eq_or_lt with h|h
      · rw [← h]; simpa
      · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos h₁ ha.le)
          (mul_neg_of_pos_of_neg h hb)
    simp [turn,ha,hb,h]
  · by_cases h : (1-t)*a+t*b < 0 <;> simp [turn,ha,hb,h]
  · by_cases h : (1-t)*a+t*b < 0 <;> simp [turn,ha,hb,h]
  · have h : ¬ ((1-t)*a+t*b < 0) :=
      not_lt_of_ge (add_nonneg (mul_nonneg h₁ (le_of_not_gt ha)) (mul_nonneg h₀ (le_of_not_gt hb)))
    simp [turn,ha,hb,h]

lemma edge_split (x a b z : E) (hz : z ∈ segment ℝ a b) :
    edge x a b = edge x a z + edge x z b := by
  rw [segment_eq_image] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  have self (p : E) : edge x p p = 0 := by simp [edge,turn]
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]
    simp [self]
  rcases ht.2.eq_or_lt with k|k
  · rw [k]
    simp [self]
  have d₀ : det a ((1-t) • a + t • b) x = t * det a b x := by
    simp only [det,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring
  have d₁ : det ((1-t) • a + t • b) b x = (1-t) * det a b x := by
    simp only [det,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring
  have hcoord : ((1-t) • a + t • b) 0 - x 0 =
      (1-t)*(a 0-x 0) + t*(b 0-x 0) := by
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring
  unfold edge
  rw [d₀,d₁,hcoord]
  unfold turn
  rw [sign_scale _ _ h, sign_scale _ _ (sub_pos.mpr k)]
  exact turn_add ht _

lemma edge_law (x : E) : PathLaw (edge x) := ⟨edge_rev x, edge_split x⟩

lemma abs_edge_le (x a b : E) : |edge x a b| ≤ 1 := by
  unfold edge turn sign
  split_ifs <;> norm_num

lemma meas_edge (a b : E) : Measurable (fun x => edge x a b) := by
  have hc : Measurable (fun x => det a b x) := by unfold det; fun_prop
  have h (u : E) : MeasurableSet {x : E | u 0 - x 0 < 0} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hh : MeasurableSet {x : E | a 0 - x 0 < 0 ↔ b 0 - x 0 < 0} := by
    rw [show {x : E | a 0 - x 0 < 0 ↔ b 0 - x 0 < 0} =
      ({x : E | a 0 - x 0 < 0} ∩ {x : E | b 0 - x 0 < 0}) ∪
      ({x : E | a 0 - x 0 < 0}ᶜ ∩ {x : E | b 0 - x 0 < 0}ᶜ) by
      ext x; simp only [mem_ofPred_eq,mem_union,mem_inter_iff,mem_compl_iff]; tauto]
    exact ((h a).inter (h b)).union ((h a).compl.inter (h b).compl)
  exact Measurable.ite hh measurable_const
    (Measurable.ite (measurableSet_lt measurable_const hc) measurable_const
      (Measurable.ite (measurableSet_lt hc measurable_const) measurable_const measurable_const))

variable {P : Set E}

def edgeInt (P : Set E) (f : C(E, ℝ)) (a b : E) : ℝ := ∫ x in P, f x * edge x a b

lemma integrable_edge (hP : IsCompact P) (f : C(E, ℝ)) (a b : E) :
    Integrable (fun x => f x * edge x a b) (volume.restrict P) := by
  have h : Integrable f (volume.restrict P) := (map_continuous f).continuousOn.integrableOn_compact hP
  apply h.mono (((map_continuous f).measurable.mul (meas_edge a b)).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun x => by
    change ‖f x * edge x a b‖ ≤ ‖f x‖
    rw [norm_mul, Real.norm_eq_abs (edge x a b)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_edge_le x a b)

lemma edgeInt_law (hP : IsCompact P) (f : C(E, ℝ)) : PathLaw (edgeInt P f) := by
  constructor
  · intro a b
    simp only [edgeInt,edge_rev _ a b,mul_neg,integral_neg]
  · intro a b z hz
    unfold edgeInt
    simp only [edge_split _ a b z hz, mul_add]
    exact integral_add (integrable_edge hP f a z) (integrable_edge hP f z b)

def ratio (F : E → E → ℝ) (a b c : E) : ℝ :=
  (F b c + F c a + F a b) / det a b c

theorem edgeInt_ratio (hP : IsPentagon P) (f : C(E, ℝ)) {a b c : E}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : det a b c ≠ 0) :
    ratio (edgeInt P f) a b c = 2 * tri f a b c := by
  have hi := integrable_edge hP.1 f
  have hsub : cell a b c ⊆ P := by
    rintro _ ⟨u,hu,rfl⟩
    exact pt_mem hP.2.1 ha hb hc hu
  have h : sign (det a b c) * (edgeInt P f b c + edgeInt P f c a + edgeInt P f a b) =
      2 * |det a b c| * tri f a b c := by
    have hi' : Integrable (fun x => f x * edge x b c + f x * edge x c a) (volume.restrict P) :=
      (hi b c).add (hi c a)
    unfold edgeInt
    rw [← integral_add (hi b c) (hi c a), ← integral_add hi' (hi a b),
      ← integral_const_mul, mul_assoc, ← integral_cell, ← integral_const_mul,
      ← Measure.restrict_restrict_of_subset hsub, ← integral_indicator (cell_compact a b c).measurableSet]
    apply setIntegral_congr_ae hP.1.measurableSet
    filter_upwards [loop_cell hd] with x hx
    intro _
    have hl := congrArg (fun r : ℝ => f x * r) hx
    simp only [loop] at hl
    by_cases h : x ∈ cell a b c
    · rw [indicator_of_mem h] at hl ⊢
      linarith only [hl]
    · rw [indicator_of_notMem h] at hl ⊢
      linarith only [hl]
  apply (div_eq_iff hd).mpr
  rcases lt_or_gt_of_ne hd with h'|h'
  · rw [abs_of_neg h',show sign (det a b c) = -1 by simp [sign,h',h'.not_gt]] at h
    linarith only [h]
  · rw [abs_of_pos h',show sign (det a b c) = 1 by simp [sign,h']] at h
    linarith only [h]

end PentMix.Table
