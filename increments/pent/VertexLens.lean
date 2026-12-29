import SlideStep

/- Two slides give the bound for every extreme point, without shape
parameters or a chosen affine normal form. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Slide
open Pair
variable {P : Set E} {a b c d e : E}

lemma compact5 (a b c d e : E) : IsCompact (body a {b,c,d,e}) :=
  (show ({a,b,c,d,e} : Set E).Finite by simp).isCompact_convexHull ℝ

lemma repeat_det (z x : E) : det z x x = 0 := by unfold det; ring

lemma quadrilateral (hl : 0 < det a b c) (hr : 0 < det a c e)
    (ha : 0 < det b e a) (hb : 0 < det b c e) : Bound a b c c e := by
  have hf : Floor b c c e := ⟨(repeat_det b c).ge,hb,hb,by simp [det]⟩
  apply step hf ha hl hr
  · intro z _ hz h
    have he : partner z b c c e = mid c e := by
      simp [partner,fanLeft,fanRight,twice,blend,hz,repeat_det,div_self h.ne']
    unfold Bound
    rw [he,twice,hz,repeat_det,zero_add,zero_add]
    exact triangle (compact5 _ _ _ _ _) (body_convex _ _) (tip _ _)
      (base _ (by simp)) (base _ (by simp)) h
  intro z _ hz h
  have he : partner z b c c e = mid b c := by
    simp [partner,fanLeft,fanRight,twice,blend,hz,repeat_det,div_self h.ne']
  unfold Bound
  rw [he,twice,hz,repeat_det,add_zero,add_zero]
  exact triangle (compact5 _ _ _ _ _) (body_convex _ _) (tip _ _)
    (base _ (by simp)) (base _ (by simp)) h

lemma moment (h : 0 < twice a b c d e) (j : Fin 2) :
    2 * twice a b c d e * (partner a b c d e) j =
    det a b c * (b j + c j) + det a c d * (c j + d j) + det a d e * (d j + e j) := by
  simp only [partner,mid,fanLeft,fanRight,blend,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  unfold twice
  ring

lemma drop_left (h : Panel a b c d e) (hz : det a b c = 0) (hk : Bound a c d d e) :
    Bound a b c d e := by
  have he : twice a c d d e = twice a b c d e := by
    simp only [twice,hz,repeat_det,add_zero,zero_add]
  have hp : partner a b c d e = partner a c d d e := by
    ext j
    apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ) < 2) h.pos).ne'
    rw [moment h.pos,← he,moment (by rw [he]; exact h.pos)]
    simp only [hz,repeat_det,zero_mul,zero_add,add_zero]
  unfold Bound
  rw [hp,← he]
  refine Half.mono hk (compact5 _ _ _ _ _) (convexHull_mono ?_)
  intro p h'
  simp only [mem_insert_iff,mem_singleton_iff] at h' ⊢
  tauto

lemma drop_right (h : Panel a b c d e) (hz : det a d e = 0) (hk : Bound a b c c d) :
    Bound a b c d e := by
  have he : twice a b c c d = twice a b c d e := by
    simp only [twice,hz,repeat_det,add_zero]
  have hp : partner a b c d e = partner a b c c d := by
    ext j
    apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ) < 2) h.pos).ne'
    rw [moment h.pos,← he,moment (by rw [he]; exact h.pos)]
    simp only [hz,repeat_det,zero_mul,add_zero]
  unfold Bound
  rw [hp,← he]
  refine Half.mono hk (compact5 _ _ _ _ _) (convexHull_mono ?_)
  intro p h'
  simp only [mem_insert_iff,mem_singleton_iff] at h' ⊢
  tauto

theorem pentagon (h : Cycle P a b c d e) : Bound a b c d e := by
  have hf : Floor b c d e := ⟨h.bcd.le,h.bce,h.bde,h.cde.le⟩
  apply step hf (by rw [det_next]; exact h.abe) h.abc h.ade
  · intro z hz ht hp
    apply drop_left hz ht
    apply quadrilateral (left_positive hf hz.high ht h.bcd) hp _ h.cde
    have k : det c e z + det z b c = det b e z + det b c e := by unfold det; ring
    linarith only [k,ht,hz.high,h.bce]
  intro z hz ht hp
  apply drop_right hz ht
  apply quadrilateral hp (right_positive hf hz.high ht h.cde) _ h.bcd
  have k : det b d z + det z d e = det b e z + det b d e := by unfold det; ring
  linarith only [k,ht,hz.high,h.bde]

def off (P : Set E) (x : E) := (1/2 : ℝ) • ((3:ℕ) • centroid P + x)

theorem vertex (hp : IsPentagon P) (ha : a ∈ P.extremePoints ℝ) :
    volume.real P ≤ 2 * volume.real (lens P (off P a)) := by
  obtain ⟨b,c,d,e,h⟩ := exists_cycle_at hp ha
  have k := pentagon h
  have he : body a {b,c,d,e} = P := by rw [body,← h.vertices,hp.hull]
  have hs : off P a = a + partner a b c d e := by
    rw [off,← h.fan_sum hp,partner,mid]
    ext j
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  unfold Bound Half at k
  rw [he,← hs,← h.area hp] at k
  exact k

end PentMix.Table.Slide
