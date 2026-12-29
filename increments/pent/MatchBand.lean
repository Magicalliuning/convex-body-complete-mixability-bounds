import IntervalMatch

/- A pair of opposite sections can be matched using consecutive sums
on the central line. No contact-set hypothesis is needed here. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Chord
open Normalize Slide
variable {P : Set E} {r s : E} {L R M t h z y : ℝ} {F : E → ℝ}

def allowed (P : Set E) (r : E) (F : E → ℝ) (M t : ℝ) :=
  ∀ a ∈ P, ∀ b ∈ P, a+b = centroid P+centroid P+t • r → M ≤ F a + F b

structure Progression (P : Set E) (r : E) (L R : ℝ) (F : E → ℝ) (M t h : ℝ) : Prop where
  cont : Continuous F
  nn : ∀ p, 0 ≤ F p
  hm : 0 < M
  top : h ≤ 1
  left : t ≤ 9/10 - 2*L
  right : 2*R - 9/10 ≤ t+h+h+h
  first : allowed P r F M t
  second : allowed P r F M (t+h)
  third : allowed P r F M (t+h+h)
  last : allowed P r F M (t+h+h+h)

def atHeight (P : Set E) (r s : E) (F : E → ℝ) (y x : ℝ) :=
  F (frame (centroid P) r s (xy x y))

lemma cost_height (hf : Continuous F) (hn : ∀ p, 0 ≤ F p) (P : Set E) (r s : E) (y : ℝ) :
    Cost (atHeight P r s F y) := by
  refine ⟨hf.comp ?_,fun x => hn _⟩
  simp only [frame_xy]
  fun_prop

lemma opposite_add (g r s : E) (x u y : ℝ) :
    frame g r s (xy x y) + frame g r s (xy u (-y)) = g+g+(x+u) • r := by
  rw [frame_xy,frame_xy,neg_smul,add_smul]
  abel

lemma from_sections (h : Axis P r s L R)
    {x u : ℝ} (hp : x ∈ sectionAt (centroid P) r s P y)
    (hq : u ∈ sectionAt (centroid P) r s P (-y)) :
    -2*L ≤ x+u ∧ x+u ≤ 2*R := by
  have he := mid_mem h.hp.2.1
    (show frame (centroid P) r s (xy x y) ∈ P from hp)
    (show frame (centroid P) r s (xy u (-y)) ∈ P from hq)
  rw [mid,← smul_add,opposite_add] at he
  have ht : centroid P+((x+u)/2) • r ∈ P := by
    convert he using 1
    ext j
    simp only [PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
    ring
  obtain ⟨ha,hb⟩ := (h.cut _).mp ht
  constructor <;> linarith only [ha,hb]

lemma allowed.section {a b c d : ℝ} (g : allowed P r F M t)
    (h₁ : sectionAt (centroid P) r s P y = Icc a b)
    (h₂ : sectionAt (centroid P) r s P (-y) = Icc c d) :
    onLine (atHeight P r s F y) (atHeight P r s F (-y)) a b c d M t := by
  intro x hx u hu he
  rw [← h₁] at hx
  rw [← h₂] at hu
  exact g _ hx _ hu ((opposite_add (centroid P) r s x u y).trans (by rw [he]))

def budget (P : Set E) (r s : E) (F : E → ℝ) (y : ℝ) :=
  cost P (centroid P) r s F y + cost P (centroid P) r s F (-y)

theorem Progression.bound (H : Progression P r L R F M t h)
    (ha : Axis P r s L R) (hy : y ∈ Icc (0:ℝ) (3/8))
    (hz : 0 < z) (hs : z ≤ 1 - 9/8*y) (hb : z+9/10 ≤ 2-81/40*y)
    (hh : h+z ≤ 2-81/40*y) (hw : z ≤ h ∨ 3*z ≤ 2-81/40*y) :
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
  exact match_intervals hF hG hz.le h₁ h₂ (hh.trans he) (hw.imp_right (fun h => h.trans he))
    ⟨H.first.section hl hr,H.second.section hl hr,H.third.section hl hr,H.last.section hl hr⟩
    (by linarith only [H.left,low,he,hb]) (by linarith only [H.right,high,he,hb])

theorem Progression.short_left (H : Progression P r L R F M t h)
    (ha : Axis P r s L R) (hh : h ≤ 9/10) (hy : y ∈ Icc (0:ℝ) (26/81)) :
    M*(2/3 - 27/40*y) ≤ budget P r s F y := by
  have hl := hy.1
  have hr := hy.2
  apply H.bound ha ⟨hl,by linarith⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · right;linarith

theorem Progression.short_right (H : Progression P r L R F M t h)
    (ha : Axis P r s L R) (hh : h ≤ 9/10) (hy : y ∈ Icc (26/81:ℝ) (3/8)) :
    M*(11/10 - 81/40*y) ≤ budget P r s F y := by
  have hl := hy.1
  have hr := hy.2
  apply H.bound ha ⟨by linarith,hr⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · right;linarith

theorem Progression.long_left (H : Progression P r L R F M t h)
    (ha : Axis P r s L R) (hh : 9/10 ≤ h) (hy : y ∈ Icc (0:ℝ) (4/81)) :
    M*(9/10 + 0*y) ≤ budget P r s F y := by
  have hl := hy.1
  have hr := hy.2
  have ht := H.top
  apply H.bound ha ⟨hl,by linarith⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · left;linarith

theorem Progression.long_right (H : Progression P r L R F M t h)
    (ha : Axis P r s L R) (hh : 9/10 ≤ h) (hy : y ∈ Icc (4/81:ℝ) (3/8)) :
    M*(1 - 81/40*y) ≤ budget P r s F y := by
  have hl := hy.1
  have hr := hy.2
  have ht := H.top
  apply H.bound ha ⟨by linarith,hr⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · left;linarith

end PentMix.Table.Chord
