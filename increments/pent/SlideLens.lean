import Ear

/- The whole range of nonempty parallel sections is fixed as soon as
the tips belong to the lenses and both reflected tips have equal height. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Slide
open Normalize Pair
variable {a a₀ a₁ b e x y m m₀ m₁ s : E} {Z K : Set E} {u v : ℝ}

lemma lens_convex (h : Convex ℝ K) (s : E) : Convex ℝ (lens K s) := by
  intro x hx y hy u v hu hv hw
  refine ⟨h hx.1 hy.1 hu hv hw,?_⟩
  change s - (u • x + v • y) ∈ K
  rw [show s - (u • x + v • y) = u • (s-x) + v • (s-y) by
    rw [smul_sub,smul_sub]
    conv_lhs => lhs; rw [← one_smul ℝ s,← hw,add_smul]
    abel]
  exact h hx.2 hy.2 hu hv hw

lemma lens_compact (h : IsCompact K) (s : E) : IsCompact (lens K s) :=
  h.inter_right (h.isClosed.preimage (continuous_const.sub continuous_id))

lemma height_mirror (b e a m x : E) :
    det b e (a + m - x) = det b e a + det b e m - det b e x := by
  simp only [det,PiLp.add_apply,PiLp.sub_apply]
  ring

lemma Roof.projection (h : Roof a b e Z) (hm : m ∈ body a Z) :
    det b e '' lens (body a Z) (a+m) = Icc (det b e m) (det b e a) := by
  apply subset_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨?_,h.bound hx.1⟩
    have hk := h.bound (x := a+m-x) hx.2
    rw [height_mirror] at hk
    linarith
  have hc : Convex ℝ (det b e '' lens (body a Z) (a+m)) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ u v hu hv hw
    exact ⟨_,lens_convex (body_convex a Z) _ hx hy hu hv hw, det_combo _ _ _ _ _ _ hw⟩
  apply hc.ordConnected.out
  · exact ⟨m,⟨hm,show a+m-m ∈ _ by rw [add_sub_cancel_right]; exact tip a Z⟩,rfl⟩
  exact ⟨a,⟨tip a Z,show a+m-a ∈ _ by rw [add_sub_cancel_left]; exact hm⟩,rfl⟩

lemma level (b e a : E) (x y : ℝ) :
    det b e (frame b (e-b) (a-b) (xy x y)) = y * det b e a := by
  rw [frame_xy]
  simp only [det,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  ring

lemma chart_det (b e a : E) : det 0 (e-b) (a-b) = det b e a := by
  simp [det]

lemma exists_section (h : det b e a ≠ 0) (K : Set E) (t : ℝ) :
    (sectionAt b (e-b) (a-b) K t).Nonempty ↔ t * det b e a ∈ det b e '' K := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,hx,level _ _ _ _ _⟩
  rintro ⟨x,hx,hxt⟩
  obtain ⟨F,hF⟩ := regular (by rw [chart_det]; exact h : det 0 (e-b) (a-b) ≠ 0) b
  obtain ⟨⟨r,y⟩,he⟩ := F.surjective x
  rw [hF] at he
  change frame b (e-b) (a-b) (xy r y) = x at he
  subst x
  rw [level] at hxt
  rw [← mul_right_cancel₀ h hxt]
  exact ⟨r,hx⟩

theorem moving_lens (h : Roof a₀ b e Z) (k : Roof a₁ b e Z) (hf : Z.Finite)
    (ha : det b e a₀ = det b e a₁)
    (h₀ : m₀ ∈ body a₀ Z) (h₁ : m₁ ∈ body a₁ Z)
    (hm : det b e m₀ = det b e m₁)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u+v=1) :
    u * volume.real (lens (body a₀ Z) (a₀+m₀)) +
    v * volume.real (lens (body a₁ Z) (a₁+m₁)) ≤
    volume.real (lens (body (u • a₀ + v • a₁) Z) (u • (a₀+m₀) + v • (a₁+m₁))) := by
  have hc (p : E) : IsCompact (body p Z) := (hf.insert p).isCompact_convexHull ℝ
  have hd : det 0 (e-b) (a₀-b) ≠ 0 := by rw [chart_det]; exact h.high.ne'
  refine parallel hd b (lens_compact (hc _) _) (lens_compact (hc _) _) (lens_compact (hc _) _)
    (lens_convex (body_convex _ _) _) (lens_convex (body_convex _ _) _)
    (lens_convex (body_convex _ _) _) ?_ hu hv hw ?_
  · intro t
    rw [exists_section h.high.ne',exists_section h.high.ne',h.projection h₀,k.projection h₁,
      hm,ha]
  intro t x z hx hz
  let p := frame b (e-b) (a₀-b) (xy x t)
  let q := frame b (e-b) (a₀-b) (xy z t)
  have he : det b e p = det b e q := (level b e a₀ x t).trans (level b e a₀ z t).symm
  refine ⟨mix_equal_height h k ha hx.1 hz.1 he hu hv hw,?_⟩
  change u • (a₀+m₀) + v • (a₁+m₁) - (u • p + v • q) ∈ body (u • a₀ + v • a₁) Z
  rw [show u • (a₀+m₀) + v • (a₁+m₁) - (u • p + v • q) =
      u • (a₀+m₀-p) + v • (a₁+m₁-q) by rw [smul_sub,smul_sub]; abel]
  refine mix_equal_height h k ha hx.2 hz.2 ?_ hu hv hw
  rw [height_mirror,height_mirror,he,ha,hm]

end PentMix.Table.Slide
