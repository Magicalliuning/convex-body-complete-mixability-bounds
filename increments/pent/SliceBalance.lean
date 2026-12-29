import FibreIntegral

/- Balanced profiles furnished by the two half-planes of a normalized
centroid chord. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Chord
open Normalize Slide
variable {P : Set E} {o r s : E} {x y z : ℝ}

theorem center_interior (hp : IsPentagon P) : centroid P ∈ interior P := by
  obtain ⟨a,b,c,d,e,h⟩ := exists_cycle hp
  have hi : fanLeft a b c d e ∈ interior P := by
    apply diagonal_inside hp.2.1 h.next.mem h.next.next.mem h.next.next.next.mem
      h.next.next.next.next.mem h.bcd h.bde
    · exact div_pos h.abc h.twice_pos
    · exact (div_lt_one h.twice_pos).mpr (by unfold twice;linarith only [h.acd,h.ade])
  have hj : fanRight a b c d e ∈ P := (h.fan_tuple hp).1 2
  have he : centroid P = (1/3:ℝ) • fanLeft a b c d e +
      (2/3:ℝ) • mid a (fanRight a b c d e) := by
    have hz := h.fan_sum hp
    rw [← Nat.cast_smul_eq_nsmul ℝ] at hz
    ext j
    have hk := congrArg (fun x : E => x j) hz
    simp only [PiLp.smul_apply,PiLp.add_apply,smul_eq_mul,Nat.cast_ofNat,mid] at hk ⊢
    linarith only [hk]
  rw [he]
  exact hp.2.1.combo_interior_self_mem_interior hi (mid_mem hp.2.1 h.mem hj)
    (by norm_num) (by norm_num) (by norm_num)

lemma small_step (ho : o ∈ interior P) (v : E) :
    ∃ t : ℝ, 0 < t ∧ o+t • v ∈ P := by
  let F := fun t : ℝ => o+t • v
  have h : IsOpen (F ⁻¹' interior P) := isOpen_interior.preimage (by unfold F;fun_prop)
  have hk : (0:ℝ) ∈ F ⁻¹' interior P := by simp [F,ho]
  obtain ⟨ε,hε,ht⟩ := Metric.isOpen_iff.mp h 0 hk
  refine ⟨ε/2,by positivity,interior_subset (ht ?_)⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
  linarith

lemma nonempty_width (h : 0 < width P o r s x) : (sectionAt o r s P x).Nonempty := by
  by_contra! hn
  simp [width,hn] at h

lemma through_sections (hp : IsPentagon P) (hr : det 0 r s ≠ 0) (hxy : x ≤ y) (hyz : y ≤ z)
    (hx : (sectionAt o r s P x).Nonempty) (hz : (sectionAt o r s P z).Nonempty) :
    (z-y)*width P o r s x + (y-x)*width P o r s z ≤ (z-x)*width P o r s y := by
  rcases (hxy.trans hyz).eq_or_lt with rfl|hxz
  · have he := hxy.antisymm hyz
    subst y
    simp
  have hd := sub_pos.mpr hxz
  let u := (z-y)/(z-x)
  let v := (y-x)/(z-x)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hyz) hd.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hxy) hd.le
  have hw : u+v=1 := by unfold u v;rw [← add_div,div_eq_iff hd.ne'];ring
  have he : u*x+v*z=y := by unfold u v;field_simp;ring
  have h := interval_sum (section_compact hr hp.1 o x) (section_compact hr hp.1 o z)
    (section_compact hr hp.1 o y) (section_convex hp.2.1 _ _ _ _)
    (section_convex hp.2.1 _ _ _ _) (section_convex hp.2.1 _ _ _ _)
    (iff_of_true hx hz) hu hv (by
      intro a ha b hb
      change frame o r s (xy (u*a+v*b) y) ∈ P
      have heq : frame o r s (xy (u*a+v*b) y) =
          u • frame o r s (xy a x) + v • frame o r s (xy b z) := by
        rw [frame_xy,frame_xy,frame_xy]
        ext j
        simp only [PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
        linear_combination -(o j)*hw - (s j)*he
      rw [heq]
      exact hp.2.1 ha hb hu hv hw)
  unfold u v at h
  unfold width
  field_simp at h
  linarith only [h]

lemma width_side (hp : IsPentagon P) (hr : det 0 r s ≠ 0)
    (hw : width P (centroid P) r s 0 = 1) : Side (width P (centroid P) r s) := by
  let g := centroid P
  have hi : Integrable (width P g r s) volume := (area_by_lines hr hp.1 g).1
  refine ⟨hw,fun _ => measureReal_nonneg,hi.integrableOn,
    (width_first hp hr).1.integrableOn,?_,fun x y z _ hxy hyz hx hz =>
      through_sections hp hr hxy hyz (nonempty_width hx) (nonempty_width hz)⟩
  obtain ⟨z,hz,h⟩ := small_step (center_interior hp) s
  have hn : (sectionAt g r s P z).Nonempty := by
    refine ⟨0,?_⟩
    change frame g r s (xy 0 z) ∈ P
    rw [frame_xy,zero_smul,add_zero]
    exact h
  have hm : (∫ y in Icc 0 z, 1+(-1/z)*y) ≤ ∫ y in Icc 0 z, width P g r s y := by
    apply setIntegral_mono_on (Continuous.integrableOn_Icc (by fun_prop))
      hi.integrableOn measurableSet_Icc
    intro y hy
    have he := through_sections hp hr hy.1 hy.2 (nonempty_width (hw ▸
      (by norm_num : (0:ℝ)<1) : 0 < width P (centroid P) r s 0)) hn
    rw [hw] at he
    field_simp
    have hv : 0 ≤ width P g r s z := measureReal_nonneg
    unfold g at *
    linarith only [he,mul_nonneg hy.1 hv]
  rw [affine_int hz.le] at hm
  have he : 1*(z-0)+-1/z*(z^2-0^2)/2 = z/2 := by field_simp;ring
  rw [he] at hm
  have hk : 0 ≤ ∫ y in Ici z, width P g r s y := integral_nonneg (fun _ => measureReal_nonneg)
  change 0 < mass (width P g r s)
  rw [mass,side_split hi.integrableOn hz.le]
  linarith

lemma width_neg (P : Set E) (o r s : E) :
    width P o r (-s) = fun t => width P o r s (-t) := by
  funext t
  have h : sectionAt o r (-s) P t = sectionAt o r s P (-t) := by
    ext x
    simp only [sectionAt,mem_ofPred_eq,frame_xy,neg_smul,smul_neg]
  rw [width,h]
  rfl

structure Normal (P : Set E) (r s : E) : Prop where
  hp : IsPentagon P
  area : det 0 r s = volume.real P
  unit : width P (centroid P) r s 0 = 1

lemma Normal.pos (h : Normal P r s) : 0 < det 0 r s := by
  rw [h.area]
  exact ENNReal.toReal_pos (area_pos h.hp).ne' h.hp.1.measure_lt_top.ne

theorem Normal.balance (h : Normal P r s) :
    Balanced (width P (centroid P) r s) (fun t => width P (centroid P) r s (-t)) := by
  let g := centroid P
  have hn : det 0 r (-s) ≠ 0 := by
    rw [show det 0 r (-s) = -det 0 r s by simp [det];ring]
    exact neg_ne_zero.mpr h.pos.ne'
  have hs := width_side h.hp hn (by simp only [width_neg,neg_zero,h.unit])
  rw [width_neg] at hs
  refine ⟨width_side h.hp h.pos.ne' h.unit,hs,?_,?_,?_⟩
  · intro x y hx hy hpx hpy
    have he := through_sections h.hp h.pos.ne' (neg_nonpos.mpr hy) hx
      (nonempty_width hpy) (nonempty_width hpx)
    rw [h.unit] at he
    linarith only [he]
  · have hi : Integrable (width P g r s) volume := (area_by_lines h.pos.ne' h.hp.1 g).1
    rw [split_integral hi]
    change (∫ y, volume.real (sectionAt g r s P y)) = 1
    rw [(area_by_lines h.pos.ne' h.hp.1 g).2,abs_of_pos (inv_pos.mpr h.pos),
      ← h.area,inv_mul_cancel₀ h.pos.ne']
  obtain ⟨hi,he⟩ := width_first h.hp h.pos.ne'
  rw [← split_integral hi] at he
  simp only [mass,neg_mul,integral_neg] at he
  unfold moment
  linarith only [he]

end PentMix.Table.Chord
