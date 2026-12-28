import PlaneFaces

/- An oriented section with prescribed split of the perimeter. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace GaugePlane

def cross (x y : V) : ℝ := x.1*y.2 - x.2*y.1
def turn (x : V) : V := (-x.2,x.1)

theorem cross_cont (x : V) : Continuous (cross x) := by
  unfold cross
  fun_prop

theorem cross_cycle {x y z : V} (he : x+y+z = 0) : cross y z = cross x y := by
  have hz : z = -(x+y) := eq_neg_of_add_eq_zero_right he
  rw [hz]
  simp only [cross, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add]
  ring

theorem cross_move {x : V} (hx : x ≠ 0) (y : V) {r : ℝ} (hr : 0 < r) :
    cross x y < cross x (y + r • turn x) := by
  have h : 0 < x.1^2+x.2^2 := by
    by_cases h₁ : x.1 = 0
    · have h₂ : x.2 ≠ 0 := fun hz => hx (Prod.ext h₁ hz)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₂)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₁) (sq_nonneg _)
  simp only [cross,turn,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith only [mul_pos hr h]

theorem step_inside {s : Set V} {y : V} (hs : IsOpen s) (hy : y ∈ s) (d : V) :
    ∃ r : ℝ, 0 < r ∧ y + r • d ∈ s := by
  have hc : Continuous (fun r : ℝ => y + r • d) := by fun_prop
  have hm : (0:ℝ) ∈ (fun r : ℝ => y + r • d) ⁻¹' s := by simpa
  have he := (hs.preimage hc).eventually_mem hm
  have hgt : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  exact (hgt.and (he.filter_mono nhdsWithin_le_nhds)).exists

variable {p : V → ℝ} {a : Form} {x y z : V} {t : ℝ}

def sectionSet (p : V → ℝ) (a : Form) (x : V) (t : ℝ) : Set V :=
  {y | gap p a y ≤ t ∧ gap p a (-(x+y)) ≤ 2-t}

theorem gap_sum (ha : a x = p x) (he : x+y+z = 0) :
    gap p a y + gap p a z = p x + p y + p z := by
  have h := congrArg a he
  rw [map_add, map_add, map_zero,ha] at h
  unfold gap
  linarith only [h]

theorem section_compact (hp : Shape p) (ha : a x = p x) (t : ℝ) :
    IsCompact (sectionSet p a x t) := by
  have hc := gap_cont hp a
  have hd : Continuous (fun y => gap p a (-(x+y))) :=
    hc.comp (continuous_const.add continuous_id').neg
  apply (hp.sublevel 2).of_isClosed_subset
    ((isClosed_le hc continuous_const).inter (isClosed_le hd continuous_const))
  intro y hy
  have hm := gap_sum (y := y) (z := -(x+y)) ha (add_neg_cancel _)
  change gap p a y ≤ t ∧ gap p a (-(x+y)) ≤ 2-t at hy
  change p y ≤ 2
  linarith only [hm,hy.1,hy.2,hp.nn x,hp.nn (-(x+y))]

theorem section_raise (hp : Shape p) (hx : x ≠ 0)
    (h₁ : gap p a y < t) (h₂ : gap p a (-(x+y)) < 2-t) :
    ∃ w ∈ sectionSet p a x t, cross x y < cross x w := by
  have hc := gap_cont hp a
  have hd : Continuous (fun w => gap p a (-(x+w))) :=
    hc.comp (continuous_const.add continuous_id').neg
  obtain ⟨r,hr,h⟩ := step_inside
    ((isOpen_lt hc (continuous_const (y := t))).inter
      (isOpen_lt hd (continuous_const (y := 2-t)))) (y := y) ⟨h₁,h₂⟩ (turn x)
  exact ⟨_,⟨le_of_lt h.1,le_of_lt h.2⟩,cross_move hx y hr⟩

theorem section_positive (hp : Shape p) (ha : a x = p x) (hx : x ≠ 0)
    (hi : p x + p (-x) < 2) (ht : 0 < t) (ht' : t < 2) :
    ∃ w ∈ sectionSet p a x t, 0 < cross x w := by
  let y := (t/2) • (-x)
  have hgap (r : ℝ) (hr : 0 < r) : gap p a ((r/2) • (-x)) < r := by
    rw [gap,hp.hom (by linarith : 0 ≤ r/2),map_smul,map_neg,ha,smul_eq_mul]
    linarith only [mul_lt_mul_of_pos_left hi hr]
  have h₂ : gap p a (-(x+y)) < 2-t := by
    rw [show -(x+y) = ((2-t)/2) • (-x) by unfold y; module]
    exact hgap _ (by linarith)
  have hc : cross x y = 0 := by
    simp [cross,y]
    ring
  obtain ⟨w,hw,hh⟩ := section_raise hp hx (hgap t ht) h₂
  exact ⟨w,hw,hc ▸ hh⟩

structure Fit (p : V → ℝ) (a : Form) (x : V) (t : ℝ) (y z : V) : Prop where
  sum : x+y+z = 0
  orient : 0 < cross x y
  left : gap p a y = t
  right : gap p a z = 2-t

theorem Polygon.section_fit (P : Polygon p) {f : P.Face} (ha : P.Peak f x) (hx : x ≠ 0)
    (hi : p x + p (-x) < 2) (ht : 0 < t) (ht' : t < 2) :
    ∃ y z, Fit p f.val x t y z := by
  obtain ⟨w,hw,hh⟩ := section_positive P.geom ha.1 hx hi ht ht'
  obtain ⟨y,hy,hmax⟩ := (section_compact P.geom ha.1 t).exists_isMaxOn ⟨w,hw⟩
    (cross_cont x).continuousOn
  have hno (v : V) (hv : cross x v = cross x y) (h₁ : gap p f.val v < t)
      (h₂ : gap p f.val (-(x+v)) < 2-t) : False := by
    obtain ⟨u,hu,hh'⟩ := section_raise P.geom hx h₁ h₂
    rw [hv] at hh'
    exact hh'.not_ge (hmax hu)
  refine ⟨y,-(x+y),add_neg_cancel _,hh.trans_le (hmax hw),?_,?_⟩
  · apply le_antisymm hy.1
    by_contra! h
    obtain ⟨r,hr,hv⟩ := step_inside
      (isOpen_lt (gap_cont P.geom f.val) (continuous_const (y := t))) (y := y) h (-x)
    apply hno (y + r • (-x)) _ hv
    · rw [show -(x+(y+r • (-x))) = -(x+y) + r • x by module]
      exact P.gap_strict ha (by linarith) hy.2 hr
    · simp [cross]
      ring
  · apply le_antisymm hy.2
    by_contra! h
    have hc : Continuous (fun v => gap p f.val (-(x+v))) :=
      (gap_cont P.geom f.val).comp (continuous_const.add continuous_id').neg
    obtain ⟨r,hr,hv⟩ := step_inside
      (isOpen_lt hc (continuous_const (y := 2-t))) (y := y) h x
    apply hno (y + r • x) _ (P.gap_strict ha ht hy.1 hr) hv
    simp [cross]
    ring

end GaugePlane
