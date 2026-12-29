import CornerBudget
import AreaWeights

/- Two explicit area ceilings. All three pair domains in the contact
triangle can be used simultaneously in the corner configuration. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.LocalAreas
open Pair Slide
variable {P : Set E} {A : Finset E} {a b c z : E} {u v w : ℝ}

def score4 (u v w : ℝ) :=
  (4*u-1)*(4*v-1)+(4*v-1)*(4*w-1)+(4*w-1)*(4*u-1)
def score5 (u v w : ℝ) :=
  (5*u-1)*(5*v-1)+(5*v-1)*(5*w-2)+(5*w-2)*(5*u-1)

lemma two_from (P : Set E) (ha : a ∈ A) (hb : b ∈ A) :
    Realized P 2 A ((4:ℕ) • centroid P - (a+b)) := by
  refine ⟨![a,b],?_,?_⟩
  · intro i
    fin_cases i
    · exact ha
    exact hb
  rw [sumFor,Fin.sum_univ_two]
  rfl

theorem four_corners (hp : IsPentagon P) (h : Insufficient P 2 A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (ht : Aligned P a b c u v w)
    (hu : 1/4 ≤ u) :
    4 * score4 u v w * volume.real (cell a b c) < volume.real P := by
  let z := (4:ℕ) • centroid P-(a+b+c)
  have he : (4*u-1) • a+(4*v-1) • b+(4*w-1) • c=z := by
    unfold z
    rw [← ht.avg,← Nat.cast_smul_eq_nsmul ℝ]
    ext j
    simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,Nat.cast_ofNat]
    ring
  have h₁ : Realized P 2 A (a+z) := by
    rw [show a+z=(4:ℕ) • centroid P-(b+c) by unfold z;abel]
    exact two_from P hb hc
  have h₂ : Realized P 2 A (b+z) := by
    rw [show b+z=(4:ℕ) • centroid P-(a+c) by unfold z;abel]
    exact two_from P ha hc
  have h₃ : Realized P 2 A (c+z) := by
    rw [show c+z=(4:ℕ) • centroid P-(a+b) by unfold z;abel]
    exact two_from P ha hb
  have H := outside_corners hp.2.1 h ht.va ht.vb ht.vc
    (by linarith only [hu]) (by linarith only [hu,ht.left])
    (by linarith only [hu,ht.left,ht.right]) (by linarith only [ht.unit])
    he h₁ h₂ h₃ (area_body hp)
  norm_num at H
  exact H

lemma big_score (hu : 59/198 ≤ u) (hv : 59/198 ≤ v) (hw : 59/198 ≤ w)
    (he : u+v+w=1) : 3/11 ≤ score4 u v w := by
  unfold score4
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv),
    mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hw),
    mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hu),he]

theorem four_ceiling (hp : IsPentagon P) (h : Insufficient P 2 A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (ht : Aligned P a b c u v w) :
    12 * volume.real (cell a b c) < 11 * volume.real P := by
  by_contra! he
  obtain ⟨hu,hv,hw⟩ := large_triangle hp ht he
  have hm := four_corners hp h ha hb hc ht (by linarith only [hu])
  linarith only [hm,he,mul_le_mul_of_nonneg_right (big_score hu hv hw ht.unit)
    (measureReal_nonneg (μ:=volume) (s:=cell a b c))]

theorem five_corners (hp : IsPentagon P) (h : Insufficient P 3 A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (ht : Aligned P a b c u v w)
    (hu : 1/5 ≤ u) (hw : 2/5 ≤ w) :
    5 * score5 u v w * volume.real (cell a b c) < volume.real P := by
  let z := (5:ℕ) • centroid P-(a+b+c+c)
  have he : (5*u-1) • a+(5*v-1) • b+(5*w-2) • c=z := by
    unfold z
    rw [← ht.avg,← Nat.cast_smul_eq_nsmul ℝ]
    ext j
    simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,Nat.cast_ofNat]
    ring
  have h₁ : Realized P 3 A (a+z) := by
    rw [show a+z=triple P b c c by unfold z triple;abel]
    exact avail P hb hc hc
  have h₂ : Realized P 3 A (b+z) := by
    rw [show b+z=triple P a c c by unfold z triple;abel]
    exact avail P ha hc hc
  have h₃ : Realized P 3 A (c+z) := by
    rw [show c+z=triple P a b c by unfold z triple;abel]
    exact avail P ha hb hc
  have H := outside_corners hp.2.1 h ht.va ht.vb ht.vc
    (by linarith only [hu]) (by linarith only [hu,ht.left]) (by linarith only [hw])
    (by linarith only [ht.unit]) he h₁ h₂ h₃ (area_body hp)
  norm_num at H
  exact H

lemma large_prefix (hp : IsPentagon P) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (ht : 60 * volume.real P ≤ 73 * volume.real (cell a b c)) :
    ∃ x ∈ P, triple P a b c = ray P (13/20) x := by
  have hv := area_body hp
  have hpos : 0 < volume.real (cell a b c) := by linarith only [hv,ht]
  have hd : det a b c ≠ 0 := by
    intro h
    rw [weighted_cell,h,abs_zero] at hpos
    linarith
  obtain ⟨z,hz,hm⟩ := outside_mean hp ha hb hc hd
  let T := volume.real (cell a b c)
  let V := volume.real P
  let q := 60*(V-T)/(13*T)
  have hq : q ∈ Icc (0:ℝ) 1 := by
    unfold q T V
    exact ⟨div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (inside_mass hp ha hb hc)))
      (by positivity),(div_le_one (by positivity)).mpr (by linarith only [ht])⟩
  refine ⟨blend z (centroid P) q,blend_mem hp.2.1 hz (Pair.centroid_mem hp) hq,?_⟩
  rw [triple,ray,← Nat.cast_smul_eq_nsmul ℝ]
  ext i
  simp only [blend,q,PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul,Nat.cast_ofNat]
  have hk : 0 < T := hpos
  field_simp
  unfold T V
  linarith only [hm i]

theorem five_ceiling (hp : IsPentagon P) (h : Avoid P 3 A (13/20)) (hA : Contacts P A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    73 * volume.real (cell a b c) < 60 * volume.real P := by
  by_contra! he
  obtain ⟨x,hx,hs⟩ := large_prefix hp (hA.inside ha) (hA.inside hb) (hA.inside hc) he
  obtain ⟨p,hp',hz⟩ := avail P ha hb hc
  exact h p hp' x hx (hz.trans hs)

end PentMix.Table.LocalAreas
