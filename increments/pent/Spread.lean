import ThreeContacts

/- Allow four consecutive reflections after a displacement of the
central line. For small spacing one reflection already suffices. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Chord
open Normalize Slide

lemma loose {F G : ℝ → ℝ} {s h M a b c d z : ℝ} (hf : Cost F) (hg : Cost G)
    (hz : 0 ≤ z) (h₁ : z ≤ b-a) (h₂ : z ≤ d-c)
    (hu : h+z ≤ b-a+(d-c)) (hw : z ≤ h ∨ h+2*z ≤ b-a+(d-c))
    (hl : fourLines F G a b c d M s h)
    (hlo : s ≤ b+d-z) (hhi : a+c+z ≤ s+h+h+h) :
    M*z ≤ charge F a b + charge G c d := by
  rcases hw with hw|hw
  · exact match_intervals hf hg hz h₁ h₂ hu (.inl hw) hl hlo hhi
  obtain ⟨h₀,hA,hB,hC⟩ := hl
  by_cases p : a+c+z ≤ s
  · exact h₀.usable hf hg hz h₁ h₂ p hlo
  by_cases q : a+c+z ≤ s+h
  · exact hA.usable hf hg hz h₁ h₂ q (by linarith only [p,hw])
  by_cases k : a+c+z ≤ s+h+h
  · exact hB.usable hf hg hz h₁ h₂ k (by linarith only [q,hw])
  exact hC.usable hf hg hz h₁ h₂ hhi (by linarith only [k,hw])

variable {P : Set E} {r s : E} {L R M t h z y : ℝ} {F : E → ℝ}

structure Spread (P : Set E) (r : E) (L R : ℝ) (F : E → ℝ) (M t h : ℝ) : Prop where
  cont : Continuous F
  nn : ∀ p, 0 ≤ F p
  hm : 0 < M
  top : h ≤ 513/500
  left : t ≤ 183/200 - 2*L
  right : 2*R - 183/200 ≤ t+h+h+h
  first : allowed P r F M t
  second : allowed P r F M (t+h)
  third : allowed P r F M (t+h+h)
  last : allowed P r F M (t+h+h+h)

theorem Spread.bound (H : Spread P r L R F M t h)
    (ha : Axis P r s L R) (hy : y ∈ Icc (0:ℝ) (3/8))
    (hz : 0 < z) (hs : z ≤ 1 - 9/8*y) (hb : z+183/200 ≤ 2-81/40*y)
    (hh : h+z ≤ 2-81/40*y) (hw : z ≤ h ∨ h+2*z ≤ 2-81/40*y) :
    M*z ≤ budget P r s F y := by
  let g := centroid P
  have hf := ha.balance
  have h₁ := hs.trans (hf.single hy)
  have h₂ : z ≤ width P g r s (-y) := hs.trans (hf.symm.single hy)
  obtain ⟨a,b,hab,hl⟩ := interval_form (section_compact ha.pos.ne' ha.hp.1 g y)
    (section_convex ha.hp.2.1 _ _ _ _) (nonempty_width (hz.trans_le h₁))
  obtain ⟨c,d,hcd,hr⟩ := interval_form (section_compact ha.pos.ne' ha.hp.1 g (-y))
    (section_convex ha.hp.2.1 _ _ _ _) (nonempty_width (hz.trans_le h₂))
  have he := hf.sum hy
  change 2-81/40*y ≤ width P g r s y + width P g r s (-y) at he
  have ha' : width P g r s y = b-a := by
    rw [width,hl,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hab)]
  have hc' : width P g r s (-y) = d-c := by
    rw [width,hr,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hcd)]
  rw [ha',hc'] at he
  rw [ha'] at h₁
  rw [hc'] at h₂
  have low := (from_sections (y:=y) (x:=a) (u:=c) ha (by rw [hl];exact left_mem_Icc.mpr hab)
    (by rw [hr];exact left_mem_Icc.mpr hcd)).1
  have high := (from_sections (y:=y) (x:=b) (u:=d) ha (by rw [hl];exact right_mem_Icc.mpr hab)
    (by rw [hr];exact right_mem_Icc.mpr hcd)).2
  have hF := cost_height H.cont H.nn P r s y
  have hG := cost_height H.cont H.nn P r s (-y)
  unfold budget cost
  rw [hl,hr]
  exact loose hF hG hz.le h₁ h₂ (hh.trans he) (hw.imp_right (fun h => h.trans he))
    ⟨H.first.section hl hr,H.second.section hl hr,H.third.section hl hr,H.last.section hl hr⟩
    (by linarith only [H.left,low,he,hb]) (by linarith only [H.right,high,he,hb])

lemma Spread.nonnegative (H : Spread P r L R F M t h) (s : E) (y : ℝ) :
    0 ≤ budget P r s F y :=
  add_nonneg (integral_nonneg (fun _ => H.nn _)) (integral_nonneg (fun _ => H.nn _))

end PentMix.Table.Chord
