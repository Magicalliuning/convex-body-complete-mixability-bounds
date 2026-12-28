import PentagonLevelRows

/-! Completing a pair of rows by two points of disjoint frame
segments. Averaging four possible assignments removes both added rows. -/
noncomputable section
namespace PentMix.Table.Level
open Twin Set

variable {P : Set E} {a b c d s x y z w : E} {h : C(E,ℝ)} {l : Plane} {H J t v : ℝ}

lemma Fits.split (u : Fits P s a b c d h l H) (ht : t ∈ Icc (0:ℝ) 1) :
    t*loss h l H c b (blend a c t) + (1-t)*loss h l H a b (blend a c t) = 0 := by
  have hz := blend_mem u.pent.2.1 u.va u.vc ht
  have ht' := loss_fan u.pent u.va u.vb u.vc hz h l H
  have h₁ : det b c (blend a c t) = t * det a b c := by
    rw [blend,det_combo _ _ _ _ _ _ (by ring),det_next a b c]
    simp [det]
  have h₂ : det c a (blend a c t) = 0 := by
    rw [blend,det_combo _ _ _ _ _ _ (by ring)]
    simp [det]
  have h₃ : det a b (blend a c t) = (1-t) * det a b c := by
    rw [blend,det_combo _ _ _ _ _ _ (by ring)]
    simp [det]
  rw [h₁,h₂,h₃,u.zero₃,flip h l H b c] at ht'
  apply mul_left_cancel₀ u.abc
  linarith only [ht']

lemma Stop.mid (u : Stop (loss h l H) a b c d z w J) :
    Stop (loss h l H) a c b d z w J := by
  refine ⟨u.ac,u.bd,?_,?_,u.ab,u.cd⟩
  · rw [flip h l H c b]; exact u.bc
  · rw [flip h l H c b]; exact u.ad

lemma Stop.right (u : Stop (loss h l H) a b c d z w J) :
    Stop (loss h l H) a b d c z w J := by
  refine ⟨?_,?_,u.bd,u.ac,u.ad,u.bc⟩
  · rw [flip h l H d c]; exact u.ab
  · rw [flip h l H d c]; exact u.cd

lemma Fits.split_cost (u : Fits P s a b c d h l H) (ht : t ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (ho : Stop (loss h l H) a b c d (blend a c t) (blend b d v) J) :
    0 ≤ J := by
  have q₁ := u.split ht
  have q₂ := u.mid.right.mid.split ht
  have q₃ := u.left.right.split hv
  have q₄ := u.turn.split hv
  rw [flip h l H c b] at q₁
  rw [flip h l H d a,flip h l H b a] at q₃
  rw [flip h l H d c] at q₄
  have k₁ := mul_le_mul_of_nonneg_left ho.ab (mul_nonneg (sub_nonneg.mpr ht.2) hv.1)
  have k₂ := mul_le_mul_of_nonneg_left ho.bc (mul_nonneg ht.1 hv.1)
  have k₃ := mul_le_mul_of_nonneg_left ho.ad (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hv.2))
  have k₄ := mul_le_mul_of_nonneg_left ho.cd (mul_nonneg ht.1 (sub_nonneg.mpr hv.2))
  linear_combination k₁ + k₂ + k₃ + k₄ - v*q₁ - (1-v)*q₂ - t*q₃ - (1-t)*q₄

def SumSeg (a b c d q : E) : Prop :=
  ∃ t ∈ Icc (0:ℝ) 1, ∃ v ∈ Icc (0:ℝ) 1, blend a b t + blend c d v = q

def Reach (a b c d q : E) : Prop :=
  SumSeg a c b d q ∨ SumSeg a b c d q ∨ SumSeg a d b c q

lemma Fits.pair (u : Fits P s a b c d h l H) (hx : x ∈ P) (hy : y ∈ P)
    (hr : Reach a b c d (s-(x+y))) :
    loss h l H a b x+loss h l H c d y ≤ H := by
  suffices 0 ≤ H-loss h l H a b x-loss h l H c d y by linarith only [this]
  rcases hr with ⟨t,ht,v,hv,he⟩|⟨t,ht,v,hv,he⟩|⟨t,ht,v,hv,he⟩
  · exact u.split_cost ht hv (u.stop hx hy (blend_mem u.pent.2.1 u.va u.vc ht)
      (blend_mem u.pent.2.1 u.vb u.vd hv) (by rw [add_assoc,he]; abel))
  · exact u.mid.split_cost ht hv (u.stop hx hy (blend_mem u.pent.2.1 u.va u.vb ht)
      (blend_mem u.pent.2.1 u.vc u.vd hv) (by rw [add_assoc,he]; abel)).mid
  · exact u.right.split_cost ht hv (u.stop hx hy (blend_mem u.pent.2.1 u.va u.vd ht)
      (blend_mem u.pent.2.1 u.vb u.vc hv) (by rw [add_assoc,he]; abel)).right

end PentMix.Table.Level
