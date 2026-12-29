import Width

/- A uniform half-area estimate for the reflections through (3g+x)/4.
Farther along the same ray, retain a homothetic copy of the lens. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Slide
open Normalize Pair
variable {P K : Set E} {x y z s t : E} {u v r D : ℝ}

lemma mix_lenses (h : Convex ℝ P) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u+v=1)
    (hx : x ∈ lens P s) (hy : y ∈ lens P t) :
    u • x + v • y ∈ lens P (u • s + v • t) := by
  refine ⟨h hx.1 hy.1 hu hv hw,?_⟩
  change u • s + v • t - (u • x + v • y) ∈ P
  rw [show u • s + v • t - (u • x + v • y) = u • (s-x) + v • (t-y) by
    rw [smul_sub,smul_sub]; abel]
  exact h hx.2 hy.2 hu hv hw

lemma convex_level (hk : IsCompact K) (hc : Convex ℝ K) (hd : 0 < D) :
    Convex ℝ {s | D ≤ volume.real (lens K s)} := by
  intro s hs t ht u v hu hv hw
  exact area_min (lens_compact hk s) (lens_compact hk t) (lens_compact hk _)
    (lens_convex hc _) (lens_convex hc _) (lens_convex hc _) hd hs ht hu hv hw
    (fun _ hx _ hy => mix_lenses hc hu hv hw hx hy)

theorem half_area (hp : IsPentagon P) (hx : x ∈ P) :
    volume.real P ≤ 2 * volume.real (lens P (off P x)) := by
  have hpos : 0 < volume.real P := ENNReal.toReal_pos (area_pos hp).ne' hp.1.measure_lt_top.ne
  let T := {s | volume.real P / 2 ≤ volume.real (lens P s)}
  have ht : Convex ℝ T := convex_level hp.1 hp.2.1 (by positivity)
  have h : Convex ℝ (off P ⁻¹' T) := by
    intro a ha b hb u v hu hv hw
    have he : off P (u • a + v • b) = u • off P a + v • off P b := by
      unfold off
      ext j
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      rw [show v=1-u by linarith only [hw]]
      ring
    rw [mem_preimage,he]
    exact ht ha hb hu hv hw
  have hs : P.extremePoints ℝ ⊆ off P ⁻¹' T := by
    intro a ha
    change volume.real P/2 ≤ volume.real (lens P (off P a))
    linarith only [vertex hp ha]
  have h' := convexHull_min hs h
  rw [hp.hull] at h'
  have hv : volume.real P/2 ≤ volume.real (lens P (off P x)) := h' hx
  linarith only [hv]

lemma area_scale (K : Set E) (z : E) (r : ℝ) :
    volume.real ((fun p => r • p + z) '' K) = r^2 * volume.real K := by
  have h : (fun p => r • p + z) = frame z (xy r 0) (xy 0 r) := by
    funext p
    ext j
    fin_cases j <;> simp [frame,xy,mul_comm,add_comm]
  have hd : det 0 (xy r 0) (xy 0 r) = r^2 := by simp [det,xy,sq]
  unfold Measure.real
  rw [h,frame_image_volume,hd,abs_of_nonneg (sq_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _)]

theorem scaled (hp : IsPentagon P) (hx : x ∈ P) (hy : y ∈ P) (hr : r ∈ Icc (0:ℝ) 1) :
    r^2 * volume.real P ≤
      2 * volume.real (lens P (r • off P x + (1-r) • (y+y))) := by
  have hs : (fun p => r • p + (1-r) • y) '' lens P (off P x) ⊆
      lens P (r • off P x + (1-r) • (y+y)) := by
    rintro _ ⟨p,hp',rfl⟩
    exact mix_lenses hp.2.1 hr.1 (sub_nonneg.mpr hr.2) (by ring) hp'
      ⟨hy,show y+y-y ∈ P by rw [add_sub_cancel_right];exact hy⟩
  have h := measureReal_mono (μ:=volume) hs (lens_compact hp.1 _).measure_lt_top.ne
  rw [area_scale] at h
  linarith only [h,mul_le_mul_of_nonneg_left (half_area hp hx) (sq_nonneg r)]

def ray (P : Set E) (t : ℝ) (x : E) := (2-t) • centroid P + t • x

theorem outward (hp : IsPentagon P) (hx : x ∈ P) {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 2) :
    2 * (2-t)^2 * volume.real P ≤ 9 * volume.real (lens P (ray P t x)) := by
  let r := (4-2*t)/3
  have hr : r ∈ Icc (0:ℝ) 1 := by
    unfold r
    exact ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  have he : r • off P x + (1-r) • (x+x) = ray P t x := by
    rw [off,← Nat.cast_smul_eq_nsmul ℝ,ray]
    ext j
    simp only [r,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
    ring
  have h := scaled hp hx hx hr
  rw [he] at h
  unfold r at h
  linarith only [h]

end PentMix.Table.Slide
