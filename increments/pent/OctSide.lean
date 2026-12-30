import OctTail

/-! One-dimensional estimates without normalizing the total area. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Eight
open Chord

variable {f g : ℝ → ℝ} {W B G : ℝ}

def unitWidth (W : ℝ) (f : ℝ → ℝ) (t : ℝ) := W⁻¹*f t

lemma restore (hW : 0 < W) (f : ℝ → ℝ) (D : Set ℝ) :
    W*(∫ t in D, unitWidth W f t) = ∫ t in D, f t := by
  unfold unitWidth
  rw [integral_const_mul,← mul_assoc,mul_inv_cancel₀ hW.ne',one_mul]

lemma lower_moment (hf : Side f) (hg : Side g) (ho : Opposite f g) :
    mass f * mass g - moment g ≤ 7*(mass f)^2/12 := by
  let u := mass f
  have hu : 0 < u := hf.pos
  have he : (∫ x in Ici 0, u*g x-x*g x) ≤
      ∫ x in Icc 0 u, (u+(-1/2)*x)+(-1/(2*u))*x^2 := by
    apply majorize_head ((hg.int.const_mul u).sub hg.first) hu.le (by fun_prop)
    · intro x hx
      have h' := mul_le_mul_of_nonneg_left (upper hg hf ho.symm hx.1)
        (sub_nonneg.mpr hx.2)
      change (u-x)*g x ≤ (u-x)*(1+1/(2*u)*x) at h'
      have hf : (u-x)*(1+1/(2*u)*x) = (u+(-1/2)*x)+(-1/(2*u))*x^2 := by
        field_simp
        ring
      rw [hf,sub_mul] at h'
      exact h'
    intro x hx
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right hx.le (hg.nn x))
  rw [integral_sub (hg.int.const_mul _) hg.first,integral_const_mul,
    quadratic_int hu.le] at he
  have hv : u*(u-0)+(-1/2)*(u^2-0^2)/2+(-1/(2*u))*(u^3-0^3)/3 = 7*u^2/12 := by
    field_simp
    ring
  exact he.trans_eq hv

theorem mass_ratio (hf : Side f) (hg : Side g) (ho : Opposite f g)
    (he : moment f = moment g) : 4*mass g ≤ 5*mass f := by
  apply le_of_mul_le_mul_left _ hf.pos
  linarith only [lower_moment hf hg ho,hf.moment_bound,he]

/-- A concave width profile dominates the initial integral of the descending
straight line of the same height and mass. -/
theorem head_estimate (hf : Side f) (hb : 0 ≤ B) (hb' : B ≤ 2*mass f) :
    B-B^2/(4*mass f) ≤ ∫ t in Icc 0 B, f t := by
  let T := 2*mass f
  have hu : 0 < T := mul_pos (by norm_num) hf.pos
  have harea (x : ℝ) (hx : 0 ≤ x) :
      (∫ t in Icc 0 x, 1+(-1/T)*t) = x-x^2/(4*mass f) := by
    rw [affine_int hx]
    have hm := hf.pos
    unfold T
    field_simp
    ring
  by_cases h : ∀ x ∈ Icc (0:ℝ) B, 1+(-1/T)*x ≤ f x
  · rw [← harea B hb]
    exact setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
      (hf.int.mono_set Icc_subset_Ici_self) measurableSet_Icc h
  push Not at h
  obtain ⟨x,hx,hx'⟩ := h
  have hx₀ : 0 < x := hx.1.lt_of_ne fun he => by
    rw [← he,mul_zero,add_zero,hf.start] at hx'
    exact lt_irrefl _ hx'
  have he : (∫ t in Ici B, f t) ≤ ∫ t in Icc B T, 1+(-1/T)*t := by
    apply majorize_head (hf.int.mono_set (Ici_subset_Ici.mpr hb)) hb' (by fun_prop)
    · intro t ht
      rcases le_or_gt (f t) 0 with h₀|h₀
      · refine h₀.trans ?_
        have ht₀ : t ≤ T := ht.2
        field_simp
        linarith
      apply le_of_mul_le_mul_left _ hx₀
      have hs := hf.initial hx.1 (hx.2.trans ht.1) h₀
      linarith only [hs,mul_le_mul_of_nonneg_left hx'.le (hb.trans ht.1)]
    intro t ht
    exact le_of_not_gt fun h' => (hf.extent (hu.trans ht) h').not_ge ht.le
  rw [affine_int (show B ≤ T from hb')] at he
  have heq : 1*(T-B)+(-1/T)*(T^2-B^2)/2 = mass f - (B-B^2/(4*mass f)) := by
    have hm := hf.pos
    unfold T
    field_simp
    ring
  rw [heq] at he
  have hsplit : mass f = (∫ t in Icc 0 B, f t) + ∫ t in Ici B, f t :=
    side_split hf.int hb
  linarith only [hsplit,he]

variable {P : Set E} {r s : E}

lemma scaled_width (hp : IsPentagon P) (hd : det 0 r s ≠ 0)
    (h0 : width P (centroid P) r s 0 = W) (hw : 0 < W) :
    Side (unitWidth W (width P (centroid P) r s)) := by
  let g := centroid P
  have hi : Integrable (width P g r s) volume := (Slide.area_by_lines hd hp.1 g).1
  have hj : Integrable (fun t => t*width P g r s t) volume := (width_first hp hd).1
  have ht : Integrable (unitWidth W (width P g r s)) volume := hi.const_mul _
  have hp' := inv_pos.mpr hw
  refine ⟨by rw [unitWidth,h0,inv_mul_cancel₀ hw.ne'],
    fun _ => mul_nonneg hp'.le measureReal_nonneg,ht.integrableOn,?_,?_,?_⟩
  · simp only [unitWidth,mul_left_comm _ W⁻¹]
    exact (hj.const_mul _).integrableOn
  · obtain ⟨z,hz,h⟩ := small_step (center_interior hp) s
    have hn : (Slide.sectionAt g r s P z).Nonempty := by
      refine ⟨0,?_⟩
      change Normalize.frame g r s (Normalize.xy 0 z) ∈ P
      rw [Normalize.frame_xy,zero_smul,add_zero]
      exact h
    have hm : (∫ y in Icc 0 z, 1+(-1/z)*y) ≤
        ∫ y in Icc 0 z, unitWidth W (width P g r s) y := by
      refine setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
        ht.integrableOn measurableSet_Icc ?_
      intro y hy
      have he := through_sections hp hd hy.1 hy.2
        (nonempty_width (show 0 < width P (centroid P) r s 0 by rwa [h0])) hn
      rw [h0] at he
      have hv : 0 ≤ width P g r s z := measureReal_nonneg
      unfold unitWidth
      rw [← div_eq_inv_mul,le_div_iff₀ hw]
      field_simp
      unfold g at *
      linarith only [he,mul_nonneg hy.1 hv]
    rw [affine_int hz.le] at hm
    have hk : 0 ≤ ∫ y in Ici z, unitWidth W (width P g r s) y :=
      integral_nonneg (fun _ => mul_nonneg hp'.le measureReal_nonneg)
    have he : 1*(z-0)+-1/z*(z^2-0^2)/2 = z/2 := by field_simp;ring
    rw [he] at hm
    change 0 < mass (unitWidth W (width P g r s))
    rw [mass,side_split ht.integrableOn hz.le]
    linarith
  · intro x y z _ hxy hyz hx hz
    have hx' := pos_of_mul_pos_right hx hp'.le
    have hz' := pos_of_mul_pos_right hz hp'.le
    have he := through_sections hp hd hxy hyz (nonempty_width hx') (nonempty_width hz')
    unfold unitWidth
    linarith only [mul_le_mul_of_nonneg_left he hp'.le]

end PentMix.Table.Eight
