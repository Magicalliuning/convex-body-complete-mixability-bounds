import TriPack

/- A three-reflection certificate without numerical integration or a
pointwise weight search. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.LocalAreas
open Pair
variable {P U V W : Set E} {A : Finset E} {k : ℕ} {a b c z x : E} {r s t : ℝ}

def Realized (P : Set E) (k : ℕ) (A : Finset E) (v : E) :=
  ∃ p : Fin k → E, (∀ j, p j ∈ A) ∧ sumFor P p = v

def Patch (P : Set E) (k : ℕ) (A : Finset E) (U : Set E) :=
  U ⊆ P ∧ MeasurableSet U ∧ ∃ v, Realized P k A v ∧ ∀ x ∈ U, v-x ∈ U

lemma patch_from_corner (hp : Convex ℝ P) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hr : 0 ≤ r) (hu : r+s+t=1) (he : r • a + s • b + t • c = z)
    (hv : Realized P k A (a+z)) : Patch P k A (corner a b c s t) :=
  ⟨corner_sub hp ha hb hc (by linarith only [hu,hr]),(corner_compact _ _ _ _ _).measurableSet,
   _,hv,fun _ => corner_flip hu he⟩

lemma Patch.pick (h : Patch P k A U) :
    ∃ p : Fin k → E, (∀ j, p j ∈ A) ∧ U ⊆ lens P (sumFor P p) ∧
      ∀ x, load (sumFor P p) (unit U) x = 2*unit U x := by
  obtain ⟨hs,_,v,⟨p,hp,rfl⟩,hv⟩ := h
  refine ⟨p,hp,fun _ hx => ⟨hs hx,hs (hv _ hx)⟩,fun x => ?_⟩
  by_cases hx : x ∈ U
  · norm_num [unit,load,hx,hv x hx]
  have hz : sumFor P p-x ∉ U := by
    intro h'
    have hh := hv _ h'
    rw [sub_sub_cancel] at hh
    exact hx hh
  simp [unit,load,hx,hz]

lemma three_regions (hU : Patch P k A U) (hV : Patch P k A V) (hW : Patch P k A W)
    (h₁ : ∀ x ∈ U, x ∈ V → x=z) (h₂ : ∀ x ∈ V, x ∈ W → x=z)
    (h₃ : ∀ x ∈ W, x ∈ U → x=z) :
    ∃ (p : Fin 3 → Fin k → E) (w : Fin 3 → E → ℝ), Routing P A p w ∧
      weight P w = volume.real U + volume.real V + volume.real W := by
  obtain ⟨p,hp,sp,lp⟩ := hU.pick
  obtain ⟨q,hq,sq,lq⟩ := hV.pick
  obtain ⟨r,hr,sr,lr⟩ := hW.pick
  refine ⟨![p,q,r],![unit U,unit V,unit W],?_,?_⟩
  · constructor
    · intro i
      fin_cases i
      · exact hp
      · exact hq
      exact hr
    · intro i
      fin_cases i
      · exact measurable_const.indicator hU.2.1
      · exact measurable_const.indicator hV.2.1
      exact measurable_const.indicator hW.2.1
    · intro i x
      fin_cases i <;> simp [unit,indicator] <;> split <;> norm_num
    · intro i x
      fin_cases i <;> simp [unit,indicator] <;> split <;> norm_num
    · intro i x hx
      fin_cases i
      · exact indicator_of_notMem (mt (@sp x) hx) (fun _ => (1:ℝ))
      · exact indicator_of_notMem (mt (@sq x) hx) (fun _ => (1:ℝ))
      exact indicator_of_notMem (mt (@sr x) hx) (fun _ => (1:ℝ))
    filter_upwards [ae_restrict_of_ae (ae_coord_ne z)] with x hx
    have hn : x ≠ z := fun h => hx (by rw [h,sub_self])
    rw [Fin.sum_univ_three]
    change load (sumFor P p) (unit U) x + load (sumFor P q) (unit V) x +
      load (sumFor P r) (unit W) x ≤ 2
    rw [lp,lq,lr]
    by_cases hu : x ∈ U
    · have hv : x ∉ V := fun h => hn (h₁ _ hu h)
      have hw : x ∉ W := fun h => hn (h₃ _ h hu)
      norm_num [unit,hu,hv,hw]
    by_cases hv : x ∈ V
    · have hw : x ∉ W := fun h => hn (h₂ _ hv h)
      norm_num [unit,hu,hv,hw]
    by_cases hw : x ∈ W <;> norm_num [unit,hu,hv,hw]
  rw [weight,Fin.sum_univ_three]
  change (∫ x in P, unit U x)+(∫ x in P, unit V x)+(∫ x in P, unit W x) = _
  rw [unit_mass hU.2.1 hU.1,unit_mass hV.2.1 hV.1,unit_mass hW.2.1 hW.1]

theorem corners (hp : Convex ℝ P) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hd : det a b c ≠ 0) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : r+s+t=1) (he : r • a + s • b + t • c = z)
    (h₁ : Realized P k A (a+z)) (h₂ : Realized P k A (b+z)) (h₃ : Realized P k A (c+z)) :
    ∃ (p : Fin 3 → Fin k → E) (w : Fin 3 → E → ℝ), Routing P A p w ∧
      weight P w = 2*(r*s+s*t+t*r)*volume.real (cell a b c) := by
  have u' : s+t+r=1 := by linarith
  have u'' : t+r+s=1 := by linarith
  have e' : s • b + t • c + r • a = z := by rw [← he];abel
  have e'' : t • c + r • a + s • b = z := by rw [← he];abel
  have hd' : det b c a ≠ 0 := by rw [det_next];exact hd
  have hd'' : det c a b ≠ 0 := by rw [det_next b c a];exact hd'
  obtain ⟨p,w,h,hw⟩ := three_regions
    (patch_from_corner hp ha hb hc hr hu he h₁)
    (patch_from_corner hp hb hc ha hs u' e' h₂)
    (patch_from_corner hp hc ha hb ht u'' e'' h₃)
    (fun _ => corner_meet hd hu he) (fun _ => corner_meet hd' u' e')
    (fun _ => corner_meet hd'' u'' e'')
  refine ⟨p,w,h,?_⟩
  rw [hw,corner_mass _ _ _ hs ht,corner_mass _ _ _ ht hr,corner_mass _ _ _ hr hs,
    weighted_cell,weighted_cell,weighted_cell,det_next b c a,det_next a b c]
  ring

lemma outside_corners (hp : Convex ℝ P) (h : Insufficient P k A)
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : r+s+t=1) (he : r • a + s • b + t • c = z)
    (h₁ : Realized P k A (a+z)) (h₂ : Realized P k A (b+z)) (h₃ : Realized P k A (c+z))
    (hpos : 0 < volume.real P) :
    ((k+2:ℕ):ℝ)*(r*s+s*t+t*r)*volume.real (cell a b c) < volume.real P := by
  by_cases hd : det a b c = 0
  · simpa [weighted_cell,hd] using hpos
  obtain ⟨p,w,hpw,hw⟩ := corners hp ha hb hc hd hr hs ht hu he h₁ h₂ h₃
  obtain ⟨B,hB,hb'⟩ := h
  have hk := (mul_le_mul_of_nonneg_left (hb' 3 p w hpw) (Nat.cast_nonneg _)).trans_lt hB
  rw [hw] at hk
  linarith only [hk]

end PentMix.Table.LocalAreas
