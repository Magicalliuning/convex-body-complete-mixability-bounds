import SliceArea

/- Split a moving vertex off along its opposite chord. Points on the far
side belong to the fixed base. Points on the near side translate linearly
at each height. -/
noncomputable section

open Set MeasureTheory
namespace PentMix.Table.Slide
open Normalize
variable {a a₀ a₁ b e x y z : E} {Z : Set E} {u v : ℝ}

def body (a : E) (Z : Set E) := convexHull ℝ (insert a Z)

lemma body_convex (a : E) (Z : Set E) : Convex ℝ (body a Z) := convex_convexHull _ _

lemma tip (a : E) (Z : Set E) : a ∈ body a Z := subset_convexHull ℝ _ (mem_insert _ _)

lemma base (a : E) {z : E} (hz : z ∈ Z) : z ∈ body a Z :=
  subset_convexHull ℝ _ (mem_insert_of_mem _ hz)

structure Roof (a b e : E) (Z : Set E) : Prop where
  hb : b ∈ Z
  he : e ∈ Z
  high : 0 < det b e a
  low : ∀ z ∈ Z, det b e z ≤ 0
  left : ∀ z ∈ Z, 0 ≤ det a b z
  right : ∀ z ∈ Z, 0 ≤ det e a z

lemma half_hull {r s : E} (hl : ∀ z ∈ Z, 0 ≤ det r s z) (hx : x ∈ convexHull ℝ Z) :
    0 ≤ det r s x := by
  have hc : Convex ℝ {p | 0 ≤ det r s p} := by
    intro p hp q hq t w ht hw h
    change 0 ≤ det r s (t • p + w • q)
    rw [det_combo _ _ _ _ _ _ h]
    exact add_nonneg (mul_nonneg ht hp) (mul_nonneg hw hq)
  exact convexHull_min (fun z hz => hl z hz) hc hx

lemma Roof.sides (h : Roof a b e Z) (hx : x ∈ body a Z) :
    0 ≤ det a b x ∧ 0 ≤ det e a x := by
  constructor
  · refine half_hull ?_ hx
    rintro z (rfl | hz)
    · simp [det]
    exact h.left z hz
  refine half_hull ?_ hx
  rintro z (rfl | hz)
  · simp [det]
  exact h.right z hz

lemma Roof.bound (h : Roof a b e Z) (hx : x ∈ body a Z) :
    det b e x ≤ det b e a := by
  obtain ⟨h₁,h₂⟩ := h.sides hx
  have h₃ := det_split a b e x
  rw [← det_next a b e] at h₃
  linarith only [h₁,h₂,h₃]

lemma Roof.above (h : Roof a b e Z) (hx : x ∈ body a Z) (ht : 0 ≤ det b e x) :
    x ∈ cell a b e := by
  exact (cell_pos (by rw [← det_next a b e]; exact h.high)).mpr
    ⟨ht,(h.sides hx).2,(h.sides hx).1⟩

lemma Roof.on_chord (h : Roof a b e Z) (hx : x ∈ body a Z) (ht : det b e x = 0) :
    x ∈ convexHull ℝ Z := by
  obtain ⟨p,hp,rfl⟩ := h.above hx ht.ge
  have heq : det b e (pt a b e p) = (1-(p 0 + p 1)) * det b e a := by
    simp only [det,pt,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  have hh := (mul_eq_zero.mp (heq.symm.trans ht)).resolve_right h.high.ne'
  rw [pt,hh,zero_smul,zero_add]
  exact convex_convexHull ℝ Z (subset_convexHull ℝ _ h.hb) (subset_convexHull ℝ _ h.he)
    hp.1 hp.2.1 (sub_eq_zero.mp hh).symm

lemma drop_tip {p : E} {w : ℝ} (hp : p ∈ convexHull ℝ Z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) (hw : w ≤ 1)
    (hz : w • (u • a + v • p) + (1-w) • a ∈ convexHull ℝ Z) :
    u • a + v • p ∈ convexHull ℝ Z := by
  rcases hu.eq_or_lt with rfl|hu'
  · rw [zero_smul,zero_add,show v=1 by linarith,one_smul]
    exact hp
  have hk : u ≤ 1-w*v := by linarith only [huv,mul_le_mul_of_nonneg_right hw hv]
  have hk' := hu'.trans_le hk
  have h' := blend_mem (convex_convexHull ℝ Z) hz hp
    (t := u/(1-w*v)) ⟨div_nonneg hu hk'.le,(div_le_one hk').mpr hk⟩
  convert h' using 1
  ext j
  simp only [blend,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  have he : u / (1-w*v) * (1-w*v) = u := div_mul_cancel₀ _ hk'.ne'
  rw [show v=1-u by linarith] at he ⊢
  linear_combination (p j - a j) * he

lemma Roof.below (h : Roof a b e Z) (hx : x ∈ body a Z) (ht : det b e x ≤ 0) :
    x ∈ convexHull ℝ Z := by
  have hd := sub_pos.mpr (ht.trans_lt h.high)
  let w := det b e a / (det b e a - det b e x)
  have hw : 0 ≤ w := div_nonneg h.high.le hd.le
  have hw' : w ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hz := (body_convex a Z) hx (tip a Z) hw (sub_nonneg.mpr hw') (by ring)
  have hk := h.on_chord hz (by
    rw [det_combo _ _ _ _ _ _ (by ring)]
    unfold w
    field_simp
    ring)
  rw [body,convexHull_insert ⟨b,h.hb⟩,convexJoin_singleton_left] at hx
  obtain ⟨p,hp,u,v,hu,hv,huv,rfl⟩ := mem_iUnion₂.mp hx
  exact drop_tip hp hu hv huv hw' hk

lemma Roof.transfer (h : Roof a b e Z) (hx : x ∈ body a Z) (z : E) :
    x + (max (det b e x) 0 / det b e a) • (z-a) ∈ body z Z := by
  rcases le_total (det b e x) 0 with ht|ht
  · rw [max_eq_right ht,zero_div,zero_smul,add_zero]
    exact convexHull_mono (subset_insert _ _) (h.below hx ht)
  rw [max_eq_left ht]
  obtain ⟨p,hp,rfl⟩ := h.above hx ht
  have heq : det b e (pt a b e p) = (1-(p 0 + p 1)) * det b e a := by
    simp only [det,pt,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [heq,mul_div_cancel_right₀ _ h.high.ne']
  convert pt_mem (body_convex z Z) (tip z Z) (base z h.hb) (base z h.he) hp using 1
  rw [pt,pt,smul_sub]
  abel

lemma mix_equal_height (h : Roof a₀ b e Z) (k : Roof a₁ b e Z)
    (ha : det b e a₀ = det b e a₁) (hx : x ∈ body a₀ Z) (hy : y ∈ body a₁ Z)
    (he : det b e x = det b e y) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u+v=1) :
    u • x + v • y ∈ body (u • a₀ + v • a₁) Z := by
  let a := u • a₀ + v • a₁
  have hx' := h.transfer hx a
  have hy' := k.transfer hy a
  rw [← ha,← he] at hy'
  have ht := body_convex a Z hx' hy' hu hv hw
  convert ht using 1
  ext j
  simp only [a,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  linear_combination -(max (det b e x) 0 / det b e a₀) * (u * a₀ j+v*a₁ j) * hw

end PentMix.Table.Slide
