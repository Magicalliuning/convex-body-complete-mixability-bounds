import SliceBalance

/- Normalize the chord through the centroid in any prescribed direction.
The transverse scale is fixed by the area of the body. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Chord
open Normalize Slide
variable {P : Set E} {r s o v : E} {L R : ℝ}

lemma section_zero (o r s : E) (x : ℝ) :
    x ∈ sectionAt o r s P 0 ↔ o+x • r ∈ P := by
  simp only [sectionAt,mem_ofPred_eq,frame_xy,zero_smul,add_zero]

lemma direction (hv : v ≠ 0) (D : ℝ) : ∃ s, det 0 v s = D := by
  by_cases h : v 0 = 0
  · have h' : v 1 ≠ 0 := by
      intro k
      apply hv
      ext i
      fin_cases i
      · exact h
      exact k
    refine ⟨xy (-(D/v 1)) 0,?_⟩
    simp [det,xy,h,h']
  exact ⟨xy 0 (D/v 0),by simp [det,xy];exact mul_div_cancel₀ D h⟩

lemma interior_chord (hp : IsPentagon P) (hv : v ≠ 0) :
    ∃ l u : ℝ, l < 0 ∧ 0 < u ∧ ∀ x : ℝ, centroid P+x • v ∈ P ↔ x ∈ Icc l u := by
  obtain ⟨s,hs⟩ := direction hv 1
  have hd : det 0 v s ≠ 0 := hs ▸ one_ne_zero
  let g := centroid P
  have ho := center_interior hp
  obtain ⟨x,hx,hx'⟩ := small_step ho v
  obtain ⟨y,hy,hy'⟩ := small_step ho (-v)
  have hp' : x ∈ sectionAt g v s P 0 := (section_zero _ _ _ _).mpr hx'
  have hn' : -y ∈ sectionAt g v s P 0 :=
    (section_zero _ _ _ _).mpr (by rw [neg_smul,← smul_neg];exact hy')
  obtain ⟨l,u,_,he⟩ := interval_form (section_compact hd hp.1 g 0) (section_convex hp.2.1 _ _ _ _)
    ⟨x,hp'⟩
  rw [he] at hp' hn'
  refine ⟨l,u,hn'.1.trans_lt (neg_neg_of_pos hy),hx.trans_le hp'.2,fun t => ?_⟩
  rw [← he,section_zero]

structure Axis (P : Set E) (r s : E) (L R : ℝ) : Prop extends Normal P r s where
  pl : 0 < L
  pr : 0 < R
  length : L+R=1
  cut : ∀ x : ℝ, centroid P+x • r ∈ P ↔ x ∈ Icc (-L) R

theorem axis (hp : IsPentagon P) (hv : v ≠ 0) :
    ∃ r s L R k, Axis P r s L R ∧ (0:ℝ) < k ∧ v = k • r := by
  obtain ⟨l,u,hl,hu,h⟩ := interior_chord hp hv
  have hd := sub_pos.mpr (hl.trans hu)
  let r := (u-l) • v
  let L := -l/(u-l)
  let R := u/(u-l)
  have hr : r ≠ 0 := smul_ne_zero hd.ne' hv
  obtain ⟨s,hs⟩ := direction hr (volume.real P)
  have hL : 0 < L := div_pos (neg_pos.mpr hl) hd
  have hR : 0 < R := div_pos hu hd
  have he : L+R=1 := by unfold L R;rw [← add_div,div_eq_iff hd.ne'];ring
  have hc (x : ℝ) : centroid P+x • r ∈ P ↔ x ∈ Icc (-L) R := by
    unfold L R r
    rw [smul_smul,h,mem_Icc,mem_Icc,← neg_div,neg_neg,div_le_iff₀ hd,le_div_iff₀ hd]
  have hw : sectionAt (centroid P) r s P 0 = Icc (-L) R := by
    ext x
    rw [section_zero,hc]
  refine ⟨r,s,L,R,(u-l)⁻¹,⟨⟨hp,hs,?_⟩,hL,hR,he,hc⟩,inv_pos.mpr hd,?_⟩
  · rw [width,hw,Real.volume_real_Icc,max_eq_left (by linarith)]
    linarith only [he]
  unfold r
  rw [inv_smul_smul₀ hd.ne']

lemma mate (hp : IsPentagon P) {x : E} (hx : x ∈ P) :
    (1/2:ℝ) • ((3:ℕ) • centroid P-x) ∈ P := by
  let T := {z | (1/2:ℝ) • ((3:ℕ) • centroid P-z) ∈ P}
  have hc : Convex ℝ T := by
    intro a ha b hb u v hu hv he
    have heq : (1/2:ℝ) • ((3:ℕ) • centroid P - (u • a + v • b)) =
        u • ((1/2:ℝ) • ((3:ℕ) • centroid P-a)) +
        v • ((1/2:ℝ) • ((3:ℕ) • centroid P-b)) := by
      ext j
      simp only [PiLp.smul_apply,PiLp.sub_apply,PiLp.add_apply,smul_eq_mul]
      rw [show v=1-u by linarith]
      ring
    change (1/2:ℝ) • ((3:ℕ) • centroid P - (u • a + v • b)) ∈ P
    rw [heq]
    exact hp.2.1 ha hb hu hv he
  have hs : P.extremePoints ℝ ⊆ T := by
    intro a ha
    obtain ⟨b,c,d,e,h⟩ := exists_cycle_at hp ha
    change (1/2:ℝ) • ((3:ℕ) • centroid P-a) ∈ P
    rw [← h.fan_sum hp,show a+fanLeft a b c d e+fanRight a b c d e-a =
      fanLeft a b c d e+fanRight a b c d e by abel,smul_add]
    exact mid_mem hp.2.1 ((h.fan_tuple hp).1 1) ((h.fan_tuple hp).1 2)
  rw [← hp.hull] at hx
  exact convexHull_min hs hc hx

lemma Axis.aspect (h : Axis P r s L R) : L ≤ 2/3 ∧ R ≤ 2/3 := by
  have he {x : ℝ} (hx : x ∈ Icc (-L) R) : -x/2 ∈ Icc (-L) R := by
    have hk := mate h.hp ((h.cut x).mpr hx)
    apply (h.cut _).mp
    convert hk using 1
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    ext j
    simp only [PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul,Nat.cast_ofNat]
    ring
  have hlr : -L ≤ R := by linarith only [h.length]
  exact ⟨by linarith only [(he (left_mem_Icc.mpr hlr)).2,h.length],
    by linarith only [(he (right_mem_Icc.mpr hlr)).1,h.length]⟩

theorem parallel_chords (hp : IsPentagon P) (hv : v ≠ 0) :
    ∃ r s L R k, Axis P r s L R ∧ (0:ℝ) < k ∧ v = k • r ∧
      ∀ y ∈ Icc (0:ℝ) (3/8),
        1 - 9/8*y ≤ width P (centroid P) r s y ∧
        1 - 9/8*y ≤ width P (centroid P) r s (-y) ∧
        2 - 81/40*y ≤ width P (centroid P) r s y + width P (centroid P) r s (-y) := by
  obtain ⟨r,s,L,R,k,h,hk,he⟩ := axis hp hv
  exact ⟨r,s,L,R,k,h,hk,he,fun _ hy =>
    ⟨h.balance.single hy,h.balance.symm.single hy,h.balance.sum hy⟩⟩

end PentMix.Table.Chord
