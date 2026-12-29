import VertexLens

/- A direct planar area comparison by normalized parallel sections.
It suffices to keep any common lower bound on the two areas. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Slide
open Normalize Pair
variable {A B C K : Set E} {l h a b r s u v D : ℝ}

def strip (l h : ℝ) (K : Set E) := sectionAt (xy 0 l) (xy 1 0) (xy 0 h) K

lemma det_strip (h : ℝ) : det 0 (xy 1 0) (xy 0 h) = h := by
  simp [xy,det]

lemma xy_eta (p : E) : xy (p 0) (p 1) = p := by
  ext j
  fin_cases j <;> rfl

lemma strip_point (l h x y : ℝ) :
    frame (xy 0 l) (xy 1 0) (xy 0 h) (xy x y) = xy x (l+h*y) := by
  rw [frame_xy]
  ext j
  fin_cases j <;> simp [xy,mul_comm]

lemma strip_mem (l h x y : ℝ) : x ∈ strip l h K y ↔ xy x (l+h*y) ∈ K := by
  unfold strip sectionAt
  rw [mem_ofPred_eq,strip_point]

lemma integral_strip (hk : IsCompact K) (l : ℝ) (hh : 0 < h) :
    Integrable (fun y => volume.real (strip l h K y)) volume ∧
    (∫ y, volume.real (strip l h K y)) = h⁻¹ * volume.real K := by
  have hd : det 0 (xy 1 0) (xy 0 h) ≠ 0 := by rw [det_strip]; exact hh.ne'
  have he := area_by_lines hd hk (xy 0 l)
  rw [det_strip,abs_of_pos (inv_pos.mpr hh)] at he
  exact he

lemma positive_width (hk : IsCompact K) (hc : Convex ℝ K) (hp : 0 < volume.real K) :
    ∃ l h : ℝ, 0 < h ∧ ∀ y, (strip l h K y).Nonempty ↔ y ∈ Icc (0:ℝ) 1 := by
  let proj (p : E) := p 1
  have ht : IsCompact (proj '' K) := hk.image (PiLp.continuous_apply _ _ _)
  have hv : Convex ℝ (proj '' K) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ u v hu hv hw
    exact ⟨_,hc hx hy hu hv hw,rfl⟩
  have hn : K.Nonempty := by
    by_contra! he
    rw [he] at hp
    simp at hp
  obtain ⟨l,r,hl,he⟩ := interval_form ht hv (hn.image proj)
  have hlt : l < r := by
    apply lt_of_le_of_ne hl
    intro h
    subst r
    have hd : det (xy 0 l) (xy 1 l) (xy 0 (l+1)) ≠ 0 := by simp [det,xy]
    have hv' : volume K = 0 := by
      apply measure_mono_null _ (ae_iff.mp (ae_det_ne hd))
      intro p hp' hn'
      have hh := mem_image_of_mem proj hp'
      rw [he,Icc_self,mem_singleton_iff] at hh
      change p 1=l at hh
      exact hn' (by simp [det,xy,hh])
    rw [measureReal_def,hv',ENNReal.toReal_zero] at hp
    exact lt_irrefl _ hp
  have hh := sub_pos.mpr hlt
  refine ⟨l,r-l,hh,fun y => ?_⟩
  have hs : (strip l (r-l) K y).Nonempty ↔ l+(r-l)*y ∈ proj '' K := by
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨_,(strip_mem _ _ _ _).mp hx,rfl⟩
    rintro ⟨p,hp',h'⟩
    refine ⟨p 0,(strip_mem _ _ _ _).mpr ?_⟩
    rw [← h']
    change xy (p 0) (p 1) ∈ K
    rwa [xy_eta]
  rw [hs,he,mem_Icc,mem_Icc]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨nonneg_of_mul_nonneg_right (by linarith only [h₁] : 0 ≤ (r-l)*y) hh,
      le_of_mul_le_mul_left (by linarith only [h₂]) hh⟩
  rintro ⟨h₁,h₂⟩
  exact ⟨le_add_of_nonneg_right (mul_nonneg hh.le h₁),
    by linarith only [mul_le_mul_of_nonneg_left h₂ hh.le]⟩

lemma strip_compact (hk : IsCompact K) (l : ℝ) (hh : 0 < h) (y : ℝ) :
    IsCompact (strip l h K y) :=
  section_compact (by rw [det_strip]; exact hh.ne') hk _ _

lemma strip_convex (hc : Convex ℝ K) (l h y : ℝ) : Convex ℝ (strip l h K y) :=
  section_convex hc _ _ _ _

lemma reciprocal (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : u+v=1) (ht : 0 < u*a + v*b) :
    (u*a + v*b)⁻¹ ≤ u*a⁻¹ + v*b⁻¹ := by
  field_simp
  have h := mul_nonneg (mul_nonneg hu hv) (sq_nonneg (a-b))
  linear_combination h - a*b*(u+v+1)*hw

lemma height_mix (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : u+v=1) : 0 < u*a + v*b := by
  rcases hu.eq_or_lt with rfl|h
  · rw [show v=1 by linarith,zero_mul,zero_add,one_mul]
    exact hb
  exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg hv hb.le)

lemma area_min (ha : IsCompact A) (hb : IsCompact B) (hc : IsCompact C)
    (va : Convex ℝ A) (vb : Convex ℝ B) (vc : Convex ℝ C)
    (hd : 0 < D) (h₁ : D ≤ volume.real A) (h₂ : D ≤ volume.real B)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u+v=1)
    (hp : ∀ x ∈ A, ∀ y ∈ B, u • x + v • y ∈ C) :
    D ≤ volume.real C := by
  obtain ⟨l,a,pa,ka⟩ := positive_width ha va (hd.trans_le h₁)
  obtain ⟨r,b,pb,kb⟩ := positive_width hb vb (hd.trans_le h₂)
  have pt := height_mix pa pb hu hv hw
  obtain ⟨hi,hi'⟩ := integral_strip ha l pa
  obtain ⟨hj,hj'⟩ := integral_strip hb r pb
  obtain ⟨hl,hl'⟩ := integral_strip hc (u*l+v*r) pt
  have he := integral_mono ((hi.const_mul u).add (hj.const_mul v)) hl
    (fun y => interval_sum (strip_compact ha l pa y) (strip_compact hb r pb y)
      (strip_compact hc _ pt y) (strip_convex va _ _ _) (strip_convex vb _ _ _)
      (strip_convex vc _ _ _) ((ka y).trans (kb y).symm) hu hv (by
        intro x hx z hz
        apply (strip_mem _ _ _ _).mpr
        have h := hp _ ((strip_mem _ _ _ _).mp hx) _ ((strip_mem _ _ _ _).mp hz)
        convert h using 1
        ext j
        fin_cases j <;> simp [xy] ; ring))
  simp only [Pi.add_apply] at he
  rw [integral_add (hi.const_mul u) (hj.const_mul v),integral_const_mul,integral_const_mul,
    hi',hj',hl'] at he
  apply le_of_mul_le_mul_left _ (inv_pos.mpr pt)
  refine le_trans (mul_le_mul_of_nonneg_right (reciprocal pa pb hu hv hw pt) hd.le) ?_
  rw [add_mul,mul_assoc,mul_assoc]
  exact le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr pa).le) hu)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (inv_pos.mpr pb).le) hv)) he

end PentMix.Table.Slide
