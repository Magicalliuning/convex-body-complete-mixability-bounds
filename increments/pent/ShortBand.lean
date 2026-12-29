import SideMoment

/- An explicit interval on which each width dominates the straight
comparison profile of equal side mass. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Chord
variable {f g : ℝ → ℝ} {s t p q r x : ℝ}

lemma Side.supporting (h : Side f) (ht : 0 < t) (he : ∃ z, t < z ∧ 0 < f z) :
    ∃ r : ℝ, (1-f t)/t ≤ r ∧
      ∀ x, 0 ≤ x → 0 < f x → f x ≤ f t + r*(t-x) := by
  let S := {w | ∃ x, 0 ≤ x ∧ x < t ∧ 0 < f x ∧ (f x-f t)/(t-x) = w}
  have hm : (1-f t)/t ∈ S := ⟨0,le_rfl,ht,by rw [h.start];norm_num,
    by rw [h.start,sub_zero]⟩
  have H {z : ℝ} (hz : t < z) (hp : 0 < f z) : (f t-f z)/(z-t) ∈ upperBounds S := by
    rintro _ ⟨x,hx,hx',hpx,rfl⟩
    rw [div_le_div_iff₀ (sub_pos.mpr hx') (sub_pos.mpr hz)]
    linarith only [h.chord x t z hx hx'.le hz.le hpx hp]
  obtain ⟨z,hz,hp⟩ := he
  have hb : BddAbove S := ⟨_,H hz hp⟩
  refine ⟨sSup S,le_csSup hb hm,fun x hx hpx => ?_⟩
  rcases lt_trichotomy x t with h'|rfl|h'
  · have hu := le_csSup hb (show (f x-f t)/(t-x) ∈ S from ⟨x,hx,h',hpx,rfl⟩)
    rw [div_le_iff₀ (sub_pos.mpr h')] at hu
    linarith only [hu]
  · simp
  have hu := csSup_le (show S.Nonempty from ⟨_,hm⟩) (H h' hpx)
  rw [le_div_iff₀ (sub_pos.mpr h')] at hu
  linarith only [hu]

lemma Side.total_bound (h : Side f) (ht : 0 < t) (hp : 0 < p) (hq : 0 ≤ q)
    (hr : p ≤ r) (hv : f t = 1-p*t)
    (hu : ∀ x, 0 ≤ x → f x ≤ 1+q*x)
    (hl : ∀ x, 0 ≤ x → 0 < f x → f x ≤ f t + r*(t-x)) :
    2*r * mass f ≤ 1 + (r-p)*(2*t+q*t^2) := by
  have hr' := hp.trans_le hr
  have hd := add_pos_of_pos_of_nonneg hr' hq
  let c := (r-p)*t/(r+q)
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (sub_nonneg.mpr hr) ht.le) hd.le
  have hct : c ≤ t := (div_le_iff₀ hd).mpr (by
    rw [mul_comm t]
    exact mul_le_mul_of_nonneg_right (by linarith) ht.le)
  have he : (r+q)*c = (r-p)*t := mul_div_cancel₀ _ hd.ne'
  have hi : (∫ x in Icc 0 c, f x) ≤ (∫ x in Icc 0 c, 1+q*x) :=
    setIntegral_mono_on (h.int.mono_set Icc_subset_Ici_self)
      (Continuous.integrableOn_Icc (by fun_prop)) measurableSet_Icc (fun x hx => hu x hx.1)
  rw [affine_int hc] at hi
  have hj : (∫ x in Ici c, f x) ≤ (1+q*c)^2/(2*r) := by
    refine mass_bound (h.int.mono_set (Ici_subset_Ici.mpr hc)) (by positivity) hr' ?_
    intro x hx hpx
    linarith only [hl x (hc.trans hx) hpx,he,hv]
  rw [le_div_iff₀ (by positivity)] at hj
  rw [mass,side_split h.int hc]
  have hk := mul_le_mul_of_nonneg_left hct (mul_nonneg hq
    (mul_nonneg (sub_nonneg.mpr hr) ht.le))
  linarith only [hj,mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*r by positivity),
    he,congrArg (fun x => q*c*x) he,hk]

theorem Side.short (h : Side f) (ht : 0 ≤ t) (hq : 0 ≤ q)
    (hu : ∀ x, 0 ≤ x → f x ≤ 1+q*x)
    (hm : t+q*t^2/2 < mass f) :
    1 - t/(2*mass f) ≤ f t := by
  rcases ht.eq_or_lt with rfl|ht'
  · simp [h.start]
  have he : ∃ z, t < z ∧ 0 < f z := by
    by_contra! hk
    have hl : mass f ≤ ∫ x in Icc 0 t, 1+q*x :=
      majorize_head h.int ht (by fun_prop) (fun x hx => hu x hx.1) hk
    rw [affine_int ht] at hl
    linarith
  by_contra! hn
  let p := (1-f t)/t
  have hf := h.pos
  have hp : 1 < 2*p*mass f := by
    unfold p
    rw [div_eq_mul_inv] at hn
    field_simp at hn ⊢
    linarith
  have hp' : 0 < p := by
    by_contra! h'
    linarith only [hp,mul_nonpos_of_nonpos_of_nonneg h' hf.le]
  obtain ⟨r,hr,hl⟩ := h.supporting ht' he
  have hv : f t = 1-p*t := by unfold p;rw [div_mul_cancel₀ _ ht'.ne'];ring
  have H := h.total_bound ht' hp' hq hr hv hu hl
  linarith only [hp,H,mul_le_mul_of_nonneg_left hm.le (sub_nonneg.mpr hr)]

lemma Balanced.product (h : Balanced f g) : 20/81 ≤ mass f * mass g := by
  linarith only [mul_nonneg (sub_nonneg.mpr h.grunbaum)
    (sub_nonneg.mpr h.symm.grunbaum),h.total]

lemma Balanced.budget (h : Balanced f g) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/8)) :
    t + 1/(2*mass g)*t^2/2 < mass f := by
  have hg := h.right.pos
  have he : mass g ≤ 5/9 := by linarith only [h.grunbaum,h.total]
  have hv : t*mass g ≤ 3/8*(5/9) := mul_le_mul ht.2 he hg.le (by norm_num)
  have hs := mul_self_le_mul_self ht.1 ht.2
  field_simp
  linarith only [hv,hs,h.product]

theorem Balanced.profile (h : Balanced f g) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/8)) :
    1 - t/(2*mass f) ≤ f t :=
  h.left.short ht.1 (div_nonneg zero_le_one (mul_pos (by norm_num) h.right.pos).le)
    (fun _ hx => upper h.left h.right h.opp hx) (h.budget ht)

theorem Balanced.single (h : Balanced f g) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/8)) :
    1 - 9/8*t ≤ f t := by
  apply le_trans _ (h.profile ht)
  have hp := h.left.pos
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h.grunbaum ht.1]

theorem Balanced.sum (h : Balanced f g) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3/8)) :
    2 - 81/40*t ≤ f t + g t := by
  apply le_trans _ (add_le_add (h.profile ht) (h.symm.profile ht))
  have hp := h.left.pos
  have hq := h.right.pos
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h.product ht.1,congrArg (fun x => t*x) h.total]

end PentMix.Table.Chord
