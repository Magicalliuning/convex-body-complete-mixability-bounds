import AreaFlux

/-! Triangle average identities, including collinear and repeated sites.
For a fixed pair of distinct sites, extend an identity in the third site
from the dense set of nondegenerate triangles. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Vary
open Normalize

variable {a b c : E}

lemma transverse (h : b ≠ c) : ∃ x : E, det x b c ≠ 0 := by
  by_contra! hz
  have h₀ := hz (xy 0 0)
  have h₁ := hz (xy 1 0)
  have h₂ := hz (xy 0 1)
  simp [det,xy] at h₀ h₁ h₂
  apply h
  ext i
  revert i
  rw [Fin.forall_fin_two]
  constructor <;> linarith only [h₀,h₁,h₂]

lemma by_transverse {T : Set E} (h : b ≠ c) (hc : IsClosed T)
    (ht : ∀ a, det a b c ≠ 0 → a ∈ T) (a : E) : a ∈ T := by
  by_cases ha : det a b c = 0
  · obtain ⟨x,hx⟩ := transverse h
    let g := fun t : ℝ => (1-t) • a + t • x
    have hg : Continuous g := by unfold g;fun_prop
    have hu : Ioi (0:ℝ) ⊆ g ⁻¹' T := by
      intro t hp
      apply ht
      unfold g
      rw [← det_next _ b c,det_combo _ _ _ _ _ _ (by ring),det_next a b c,ha,
        mul_zero,zero_add,det_next x b c]
      exact mul_ne_zero (ne_of_gt hp) hx
    have h₀ : (0:ℝ) ∈ g ⁻¹' T := closure_minimal hu (hc.preimage hg)
      (by rw [closure_Ioi];exact (show (0:ℝ) ≤ 0 from le_rfl))
    simpa [g] using h₀
  exact ht a ha

lemma cycle_all (F : C(E,ℝ)) (a b c : E) :
    tri F b c a = tri F a b c ∧ tri F c a b = tri F a b c := by
  by_cases he : b=c
  · by_cases he' : a=c
    · subst a;subst b;exact ⟨rfl,rfl⟩
    subst b
    let T := {x | tri F c x a = tri F a c x} ∩ {x | tri F x a c = tri F a c x}
    have ht : IsClosed T :=
      (isClosed_eq (cont_tri F continuous_const continuous_id continuous_const)
        (cont_tri F continuous_const continuous_const continuous_id)).inter
        (isClosed_eq (cont_tri F continuous_id continuous_const continuous_const)
          (cont_tri F continuous_const continuous_const continuous_id))
    refine by_transverse (T:=T) he' ht ?_ c
    intro x hx
    have h₁ := decomposition F a c x
    have h₂ := decomposition F c x a
    have h₃ := decomposition F x a c
    unfold piece at h₁ h₂ h₃
    rw [det_next x a c] at h₁
    rw [det_next a c x,det_next x a c] at h₂
    constructor <;> apply mul_left_cancel₀ hx <;> linarith only [h₁,h₂,h₃]
  let T := {x | tri F b c x = tri F x b c} ∩ {x | tri F c x b = tri F x b c}
  have ht : IsClosed T :=
    (isClosed_eq (cont_tri F continuous_const continuous_const continuous_id)
      (cont_tri F continuous_id continuous_const continuous_const)).inter
      (isClosed_eq (cont_tri F continuous_const continuous_id continuous_const)
        (cont_tri F continuous_id continuous_const continuous_const))
  refine by_transverse (T:=T) he ht ?_ a
  intro x hx
  have h₁ := decomposition F x b c
  have h₂ := decomposition F b c x
  have h₃ := decomposition F c x b
  unfold piece at h₁ h₂ h₃
  rw [det_next x b c] at h₂
  rw [det_next b c x,det_next x b c] at h₃
  constructor <;> apply mul_left_cancel₀ hx <;> linarith only [h₁,h₂,h₃]

lemma reverse_all (F : C(E,ℝ)) (a b c : E) : tri F a c b = tri F a b c := by
  by_cases he : b=c
  · subst c; rfl
  refine by_transverse (T:={x | tri F x c b = tri F x b c}) he
    (isClosed_eq (cont_tri F continuous_id continuous_const continuous_const)
      (cont_tri F continuous_id continuous_const continuous_const)) ?_ a
  intro x hx
  have h₁ := decomposition F x b c
  have h₂ := decomposition F x c b
  unfold piece at h₁ h₂
  rw [show det x c b = -det x b c by unfold det;ring] at h₂
  change tri F x c b = tri F x b c
  apply mul_left_cancel₀ hx
  linarith only [h₁,h₂,line_rev F x b,line_rev F b c,line_rev F c x]

theorem divide_side (F : C(E,ℝ)) (a b c : E) (t : ℝ) :
    let z := (1-t) • b + t • c
    tri F a b c = t*tri F a b z + (1-t)*tri F a z c := by
  intro z
  by_cases he : b=c
  · have hz : z=b := by unfold z;rw [← he,← add_smul,sub_add_cancel,one_smul]
    rw [hz,← he]
    ring
  let T := {x | tri F x b c = t*tri F x b z + (1-t)*tri F x z c}
  have ht : IsClosed T :=
    isClosed_eq (cont_tri F continuous_id continuous_const continuous_const)
      ((continuous_const.mul (cont_tri F continuous_id continuous_const continuous_const)).add
        (continuous_const.mul (cont_tri F continuous_id continuous_const continuous_const)))
  refine by_transverse (T:=T) he ht ?_ a
  intro x hx
  have h₁ := decomposition F x b c
  have h₂ := decomposition F x b z
  have h₃ := decomposition F x z c
  have h₄ := decomposition F b z c
  have hz (p q : E) : det p q z = (1-t)*det p q b+t*det p q c :=
    det_combo _ _ _ _ _ _ (by ring)
  have ha : det x b z = t*det x b c := by rw [hz];simp [det]
  have hb : det x z c = (1-t)*det x b c := by
    rw [det_next c x z,hz,show det c x b = det x b c by rw [← det_next c x b],
      show det c x c=0 by simp [det],mul_zero,add_zero]
  have hc : det b z c = 0 := by rw [det_next c b z,hz];simp [det]
  unfold piece at h₁ h₂ h₃ h₄
  rw [ha] at h₂
  rw [hb] at h₃
  rw [hc,zero_mul] at h₄
  change tri F x b c = t*tri F x b z + (1-t)*tri F x z c
  apply mul_left_cancel₀ hx
  linarith only [h₁,h₂,h₃,h₄,line_rev F x z,line_rev F b c]

end PentMix.Table.Vary
