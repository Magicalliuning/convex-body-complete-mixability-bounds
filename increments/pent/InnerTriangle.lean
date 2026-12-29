import ContactRatio

/- A central reflected copy of the whole pentagon lies strictly inside
each triangle of zeros whose barycenter is the area centroid with
positive coefficients. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Chord
open Pair Slide
variable {P : Set E} {F : E → ℝ} {M u v w r s t : ℝ} {a b c z : E}

private lemma on_affine_line {a b c : E} (hab : a ≠ b) (he : det a b c = 0) :
    ∃ t : ℝ, a + t • (b-a) = c := by
  unfold det at he
  by_cases h : b 0 - a 0 = 0
  · have h' : b 1 - a 1 ≠ 0 := by
      intro ht
      apply hab
      ext i
      fin_cases i
      · exact (sub_eq_zero.mp h).symm
      · exact (sub_eq_zero.mp ht).symm
    refine ⟨(c 1-a 1)/(b 1-a 1), ?_⟩
    ext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp only [PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul] <;> field_simp <;> linarith only [he]
  · refine ⟨(c 0-a 0)/(b 0-a 0), ?_⟩
    ext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp only [PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul] <;> field_simp <;> linarith only [he]

lemma Centered.det_ne (h : Centered P F a b c u v w) (H : Separator P F M) :
    det a b c ≠ 0 := by
  have hab : a ≠ b := by
    intro he
    have hk := (h.ratio H h.ha.1 (r:=102) (s:=-101) (t:=0)
      (by norm_num) (by rw [he,zero_smul,add_zero,← add_smul];norm_num)).1
    linarith only [hk,h.unit,h.hv,h.hw]
  intro he
  obtain ⟨d,hd⟩ := on_affine_line hab he
  have hk := (h.ratio H h.ha.1 (r:=1-102*(1-d)) (s:=-102*d) (t:=102)
    (by ring) (by
      rw [← hd]
      ext j
      simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
      ring)).2.2
  linarith only [hk,h.unit,h.hu,h.hv]

def weight (a b c p : E) := det b c p / det a b c

lemma represent (h : det a b c ≠ 0) (z : E) :
    weight a b c z + weight b c a z + weight c a b z = 1 ∧
    weight a b c z • a + weight b c a z • b + weight c a b z • c = z := by
  unfold weight
  rw [det_next b c a,det_next a b c]
  constructor
  · rw [← add_div,← add_div,det_split,div_self h]
  ext j
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  linarith only [det_coords a b c z j]

lemma weight_combo (h : det a b c ≠ 0) (hs : u+v+w=1)
    (hz : u • a + v • b + w • c = z) : weight a b c z = u := by
  rw [weight,div_eq_iff h,← hz,show w=1-(u+v) by linarith]
  simp only [det,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
  ring

lemma Centered.inner_weight (h : Centered P F a b c u v w) (H : Separator P F M) (hz : z ∈ P) :
    0 < weight a b c (anchor P z) := by
  have hd := h.det_ne H
  obtain ⟨hk,he⟩ := represent hd z
  have hr := (h.ratio H hz hk he).1
  have hw : weight a b c (anchor P z) =
      (101/100)*weight a b c (centroid P) - (1/100)*weight a b c z := by
    unfold weight anchor
    rw [sub_eq_add_neg,← neg_smul,det_combo _ _ _ _ _ _ (by norm_num)]
    ring
  rw [hw,weight_combo hd h.unit h.avg]
  linarith only [hr]

lemma triangle_interior (h : det a b c ≠ 0)
    (ha : 0 < weight a b c z) (hb : 0 < weight b c a z) (hc : 0 < weight c a b z) :
    z ∈ interior (cell a b c) := by
  let K (p q r : E) := {x | 0 < weight p q r x}
  have ho (p q r : E) : IsOpen (K p q r) :=
    isOpen_lt continuous_const (by unfold weight;unfold det;fun_prop : Continuous (weight p q r))
  have hs : K a b c ∩ K b c a ∩ K c a b ⊆ cell a b c := by
    rintro x ⟨⟨hp,hq⟩,hr⟩
    change 0 < weight a b c x at hp
    change 0 < weight b c a x at hq
    change 0 < weight c a b x at hr
    unfold weight at hp hq hr
    rw [det_next b c a,det_next a b c] at hr
    rw [det_next a b c] at hq
    exact (mem_cell h).mpr ⟨hp.le,hq.le,hr.le⟩
  exact interior_maximal hs (((ho a b c).inter (ho b c a)).inter (ho c a b)) ⟨⟨ha,hb⟩,hc⟩

theorem Centered.inside (h : Centered P F a b c u v w) (H : Separator P F M) :
    anchor P '' P ⊆ interior (cell a b c) := by
  rintro _ ⟨p,hp,rfl⟩
  exact triangle_interior (h.det_ne H) (h.inner_weight H hp)
    (h.cycle.inner_weight H hp) (h.cycle.cycle.inner_weight H hp)

theorem Centered.area (h : Centered P F a b c u v w) (H : Separator P F M) :
    volume.real P ≤ 10000 * volume.real (cell a b c) := by
  have he : anchor P = fun x => (-1/100:ℝ) • x + (101/100:ℝ) • centroid P := by
    funext x
    rw [anchor,neg_div,neg_smul,add_comm,sub_eq_add_neg]
  have hh := measureReal_mono (μ:=volume) ((h.inside H).trans interior_subset)
    (cell_compact _ _ _).measure_lt_top.ne
  rw [he,area_scale] at hh
  linarith only [hh]

end PentMix.Table.Chord
