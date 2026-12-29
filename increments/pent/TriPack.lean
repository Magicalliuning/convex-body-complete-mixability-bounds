import JointBudget
import BoxAreas

/- Rectangles in triangle coordinates. Three corner regions are
symmetric under three different reflections and meet only at the
point of prescribed barycentric coordinates. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.LocalAreas
open Pair Slide Normalize
variable {P : Set E} {a b c z x : E} {r s t : ℝ}

lemma box_compact (s t : ℝ) : IsCompact (box s t) := by
  have he : box s t = (fun p : ℝ × ℝ => xy p.1 p.2) '' (Icc 0 s ×ˢ Icc 0 t) := by
    ext p
    constructor
    · intro hp
      exact ⟨(p 0,p 1),hp,xy_eta _⟩
    rintro _hp
    obtain ⟨⟨u,v⟩,h,rfl⟩ := _hp
    exact h
  have hc : Continuous (fun p : ℝ × ℝ => xy p.1 p.2) := by
    have hd : det 0 (xy 1 0) (xy 0 1) ≠ 0 := by simp [det,xy]
    obtain ⟨F,hF⟩ := regular hd 0
    have hf := F.continuous
    rw [hF] at hf
    convert hf using 1
    funext p
    rw [chart,frame_xy]
    ext j
    fin_cases j <;> simp [xy]
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).image hc

def corner (a b c : E) (s t : ℝ) := pt a b c '' box s t

lemma corner_compact (a b c : E) (s t : ℝ) : IsCompact (corner a b c s t) :=
  (box_compact s t).image (cont_pt _ _ _)

lemma corner_mass (a b c : E) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    volume.real (corner a b c s t) = 2 * (s*t) * volume.real (cell a b c) := by
  rw [weighted_cell,corner,measureReal_def,volume_pt_image,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),← measureReal_def,box_area hs ht]
  ring

lemma corner_sub (hp : Convex ℝ P) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (h : s+t ≤ 1) : corner a b c s t ⊆ P := by
  rintro _ ⟨p,⟨⟨h₁,h₂⟩,h₃,h₄⟩,rfl⟩
  exact pt_mem hp ha hb hc ⟨h₁,h₃,(add_le_add h₂ h₄).trans h⟩

lemma corner_flip (hs : r+s+t=1) (he : r • a + s • b + t • c = z)
    (hx : x ∈ corner a b c s t) : a+z-x ∈ corner a b c s t := by
  obtain ⟨p,⟨⟨h₁,h₂⟩,h₃,h₄⟩,rfl⟩ := hx
  refine ⟨xy (s-p 0) (t-p 1),
    ⟨⟨sub_nonneg.mpr h₂,sub_le_self _ h₁⟩,sub_nonneg.mpr h₄,sub_le_self _ h₃⟩,?_⟩
  rw [← he,pt,pt]
  change (1-((s-p 0)+(t-p 1))) • a + (s-p 0) • b + (t-p 1) • c = _
  ext j
  simp only [PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul]
  linear_combination -(a j)*hs

lemma corner_coordinates (hd : det a b c ≠ 0)
    (hx : x ∈ corner a b c s t) :
    Chord.weight b c a x ≤ s ∧ Chord.weight c a b x ≤ t := by
  obtain ⟨p,hp,rfl⟩ := hx
  have h₁ : det b c a ≠ 0 := by rw [det_next];exact hd
  have h₂ : det c a b ≠ 0 := by rw [det_next b c a];exact h₁
  have hv := Chord.weight_combo (z:=pt a b c p) (u:=p 0) (v:=p 1)
    (w:=1-(p 0+p 1)) h₁ (by ring) (by unfold pt;abel)
  have hw := Chord.weight_combo (z:=pt a b c p) (u:=p 1) (v:=1-(p 0+p 1))
    (w:=p 0) h₂ (by ring) (by unfold pt;abel)
  rw [hv,hw]
  exact ⟨hp.1.2,hp.2.2⟩

lemma corner_meet (hd : det a b c ≠ 0) (hs : r+s+t=1)
    (he : r • a + s • b + t • c = z) (hx : x ∈ corner a b c s t)
    (hy : x ∈ corner b c a t r) : x=z := by
  have h₁ := corner_coordinates hd hx
  have h₂ := corner_coordinates (by rw [det_next];exact hd : det b c a ≠ 0) hy
  obtain ⟨hk,hl⟩ := Chord.represent hd x
  have ha : Chord.weight a b c x = r := by linarith only [h₁.1,h₁.2,h₂.2,hs,hk]
  have hb : Chord.weight b c a x = s := by linarith only [h₁.1,h₁.2,h₂.2,hs,hk]
  have hc : Chord.weight c a b x = t := by linarith only [h₁.1,h₁.2,h₂.2,hs,hk]
  rwa [ha,hb,hc,he,eq_comm] at hl

end PentMix.Table.LocalAreas
