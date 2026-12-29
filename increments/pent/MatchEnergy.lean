import MatchBand

/- The integrated budgets are both strictly larger than one fifth. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Chord
open Normalize Slide
variable {P : Set E} {r s : E} {L R M t h : ℝ} {F : E → ℝ}

lemma budget_integral (ha : Axis P r s L R) (hf : Continuous F) :
    Integrable (budget P r s F) volume ∧
    mass (budget P r s F) = (volume.real P)⁻¹ * ∫ p in P, F p := by
  obtain ⟨hi,he⟩ := fubini ha.pos.ne' (centroid P) ha.hp.1 hf
  have hj : Integrable (fun y : ℝ => cost P (centroid P) r s F (-y)) volume :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hi
  refine ⟨hi.add hj,?_⟩
  rw [abs_of_pos (inv_pos.mpr ha.pos),ha.area] at he
  unfold mass budget
  rw [integral_add hi.integrableOn hj.integrableOn]
  exact (split_integral hi).trans he

lemma Progression.nonnegative (H : Progression P r L R F M t h) (s : E) (y : ℝ) :
    0 ≤ budget P r s F y :=
  add_nonneg (integral_nonneg (fun _ => H.nn _)) (integral_nonneg (fun _ => H.nn _))

lemma two_parts {f : ℝ → ℝ} (hi : Integrable f volume) (hp : ∀ x, 0 ≤ f x)
    {u v a b c d : ℝ} (hu : 0 ≤ u) (hv : u ≤ v)
    (h₁ : ∀ y ∈ Icc 0 u, M*(a+b*y) ≤ f y)
    (h₂ : ∀ y ∈ Icc u v, M*(c+d*y) ≤ f y) :
    M*(a*u+b*u^2/2 + (c*(v-u)+d*(v^2-u^2)/2)) ≤ mass f := by
  have hlow {l r x z : ℝ} (hl : l ≤ r) (hk : ∀ y ∈ Icc l r, M*(x+z*y) ≤ f y) :
      M*(x*(r-l)+z*(r^2-l^2)/2) ≤ ∫ y in Icc l r, f y := by
    have H := setIntegral_mono_on (μ:=volume)
      (Continuous.integrableOn_Icc (show Continuous (fun y : ℝ => M*(x+z*y)) by fun_prop))
      hi.integrableOn measurableSet_Icc hk
    rw [integral_const_mul,affine_int hl] at H
    exact H
  have hz : 0 ≤ ∫ y in Ici v, f y := integral_nonneg (f:=f) hp
  rw [mass,side_split hi.integrableOn hu,side_split hi.integrableOn hv]
  linarith only [hlow hu h₁,hlow hv h₂,hz]

theorem Progression.fifth (H : Progression P r L R F M t h) (ha : Axis P r s L R) :
    M/5 < (volume.real P)⁻¹ * ∫ p in P, F p := by
  obtain ⟨hi,he⟩ := budget_integral ha H.cont
  rw [← he]
  rcases le_total h (9/10) with hh|hh
  · have hk := two_parts hi (H.nonnegative s) (u:=26/81) (v:=3/8) (by norm_num) (by norm_num)
      (a:=2/3) (b:=-(27/40)) (c:=11/10) (d:=-(81/40)) (M:=M)
      (by intro y hy;simpa only [neg_mul,← sub_eq_add_neg] using H.short_left ha hh hy)
      (by intro y hy;simpa only [neg_mul,← sub_eq_add_neg] using H.short_right ha hh hy)
    linarith only [hk,H.hm]
  have hk := two_parts hi (H.nonnegative s) (u:=4/81) (v:=3/8) (by norm_num) (by norm_num)
    (a:=9/10) (b:=0) (c:=1) (d:=-(81/40)) (M:=M) (fun _ hy => H.long_left ha hh hy)
    (by intro y hy;simpa only [neg_mul,← sub_eq_add_neg] using H.long_right ha hh hy)
  linarith only [hk,H.hm]

theorem Progression.contradiction (H : Progression P r L R F M t h) (ha : Axis P r s L R)
    (hs : 5 * (∫ p in P, F p) < M * volume.real P) : False := by
  have hh := H.fifth ha
  have hp := ha.pos
  rw [ha.area] at hp
  rw [← div_eq_inv_mul,lt_div_iff₀ hp] at hh
  linarith only [hh,hs]

end PentMix.Table.Chord
