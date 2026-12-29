import LineProfile

/- The planar Grünbaum constant via a comparison with a linear width
profile of equal mass. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Chord
variable {f g : ℝ → ℝ} {x y u : ℝ}

lemma Side.initial (h : Side f) (hx : 0 ≤ x) (hy : x ≤ y) (hp : 0 < f y) :
    y - x + x*f y ≤ y*f x := by
  have hv := h.chord 0 x y le_rfl hx hy (by rw [h.start]; norm_num) hp
  rw [h.start] at hv
  linarith only [hv]

lemma Side.extent (h : Side f) (hx : 0 < x) (hp : 0 < f x) : x < 2*mass f := by
  have hl : (∫ y in Icc 0 x, 1 + ((f x - 1)/x)*y) ≤ ∫ y in Icc 0 x, f y := by
    refine setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
      (h.int.mono_set Icc_subset_Ici_self) measurableSet_Icc ?_
    intro y hy
    field_simp
    linarith only [h.initial hy.1 hy.2 hp]
  rw [affine_int hx.le] at hl
  have he : 1*(x-0)+(f x-1)/x*(x^2-0^2)/2 = (1+f x)*x/2 := by field_simp;ring
  rw [he] at hl
  have hz := integral_nonneg (f:=f) (μ:=volume.restrict (Ici x)) h.nn
  rw [mass,side_split h.int hx.le]
  linarith only [hz,hl,mul_pos hp hx]

lemma Side.crossing (h : Side f) (hu : 0 < u) :
    ∃ b : ℝ, ∀ x ∈ Icc 0 u, (x-b)*f x ≤ (x-b)*(1-x/u) := by
  let S := {x | x ∈ Icc (0:ℝ) u ∧ 1-x/u ≤ f x ∧ 0 < f x}
  have hn : S.Nonempty := ⟨0,⟨le_rfl,hu.le⟩,by simp [h.start]⟩
  have hb : BddAbove S := ⟨u,fun _ hx => hx.1.2⟩
  refine ⟨sSup S,fun x hx => ?_⟩
  rcases lt_trichotomy x (sSup S) with hx'|hx'|hx'
  · obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup hn hx'
    apply mul_le_mul_of_nonpos_left _ (sub_nonpos.mpr hx'.le)
    apply le_of_mul_le_mul_left _ (hx.1.trans_lt hxy)
    rw [show y*(1-x/u)=y-x+x*(1-y/u) by ring]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hy.2.1 hx.1) _).trans
      (h.initial hx.1 hxy.le hy.2.2)
  · rw [hx',sub_self,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hx'.le)
  exact le_of_not_gt (fun hk => hx'.not_ge (le_csSup hb (show x ∈ S from ⟨hx,hk.le,lt_of_le_of_lt (sub_nonneg.mpr ((div_le_one hu).mpr hx.2)) hk⟩)))

lemma Side.moment_bound (h : Side f) : moment f ≤ 2*(mass f)^2/3 := by
  let u := 2*mass f
  have hu : 0 < u := mul_pos (by norm_num) h.pos
  obtain ⟨b,hb⟩ := h.crossing hu
  have he : (∫ x in Ici 0, x*f x-b*f x) ≤
      ∫ x in Icc 0 u, (-b+(1+b/u)*x)+(-1/u)*x^2 := by
    apply majorize_head (h.first.sub (h.int.const_mul b)) hu.le (by fun_prop)
    · intro x hx
      change x*f x-b*f x ≤ _
      rw [← sub_mul,show (-b+(1+b/u)*x)+(-1/u)*x^2 = (x-b)*(1-x/u) by ring]
      exact hb x hx
    intro x hx
    have h' : f x ≤ 0 := le_of_not_gt fun hp => (h.extent (hu.trans hx) hp).not_ge hx.le
    change x*f x-b*f x ≤ 0
    rw [le_antisymm h' (h.nn x)]
    simp
  rw [integral_sub h.first (h.int.const_mul b),integral_const_mul,quadratic_int hu.le] at he
  change moment f - b*mass f ≤ _ at he
  have hv : -b*(u-0)+(1+b/u)*(u^2-0^2)/2+(-1/u)*(u^3-0^3)/3 =
      -b*mass f+2*(mass f)^2/3 := by
    have hp := h.pos
    unfold u
    field_simp
    ring
  linarith only [he,hv]

lemma Balanced.lower_moment (h : Balanced f g) :
    mass f * mass g - moment g ≤ 7*(mass f)^2/12 := by
  let u := mass f
  have hu : 0 < u := h.left.pos
  have he : (∫ x in Ici 0, u*g x-x*g x) ≤
      ∫ x in Icc 0 u, (u+(-1/2)*x)+(-1/(2*u))*x^2 := by
    apply majorize_head ((h.right.int.const_mul u).sub h.right.first) hu.le (by fun_prop)
    · intro x hx
      have h' := mul_le_mul_of_nonneg_left (upper h.right h.left h.opp.symm hx.1)
        (sub_nonneg.mpr hx.2)
      change (u-x)*g x ≤ (u-x)*(1+1/(2*u)*x) at h'
      have hf : (u-x)*(1+1/(2*u)*x) = (u+(-1/2)*x)+(-1/(2*u))*x^2 := by
        field_simp
        ring
      rw [hf,sub_mul] at h'
      exact h'
    intro x hx
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right hx.le (h.right.nn x))
  rw [integral_sub (h.right.int.const_mul _) h.right.first,integral_const_mul,
    quadratic_int hu.le] at he
  have hv : u*(u-0)+(-1/2)*(u^2-0^2)/2+(-1/(2*u))*(u^3-0^3)/3 = 7*u^2/12 := by
    field_simp
    ring
  exact he.trans_eq hv

theorem Balanced.grunbaum (h : Balanced f g) : 4/9 ≤ mass f := by
  apply le_of_mul_le_mul_left _ h.left.pos
  have he := h.lower_moment
  rw [← h.center] at he
  linarith only [he,h.left.moment_bound,congrArg (fun z => mass f * z) h.total]

end PentMix.Table.Chord
