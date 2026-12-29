import Displaced

/- No affine coordinate of a body point can be too large relative to
the corresponding centroid coordinate in a triangle of zeros. -/
noncomputable section
open Set
namespace PentMix.Table.Chord
open Pair
variable {P : Set E} {F : E → ℝ} {M u v w r s t : ℝ} {a b c z : E}

structure Centered (P : Set E) (F : E → ℝ) (a b c : E) (u v w : ℝ) : Prop where
  ha : free P F a
  hb : free P F b
  hc : free P F c
  hu : 0 < u
  hv : 0 < v
  hw : 0 < w
  unit : u+v+w=1
  avg : u • a + v • b + w • c = centroid P

lemma Centered.cycle (h : Centered P F a b c u v w) :
    Centered P F b c a v w u := by
  refine ⟨h.hb,h.hc,h.ha,h.hv,h.hw,h.hu,by linarith only [h.unit],?_⟩
  rw [← h.avg]
  abel

lemma Centered.max_ratio (h : Centered P F a b c u v w) (H : Separator P F M)
    (hz : z ∈ P) (hk : r+s+t=1) (he : r • a + s • b + t • c = z)
    (hs : s/v ≤ r/u) (ht : t/w ≤ r/u) : r/u < 101 := by
  let d := r/u
  have hd : d*u=r := div_mul_cancel₀ _ h.hu.ne'
  have h₁ : 0 ≤ d*v-s := sub_nonneg.mpr ((div_le_iff₀ h.hv).mp hs)
  have h₂ : 0 ≤ d*w-t := sub_nonneg.mpr ((div_le_iff₀ h.hw).mp ht)
  by_contra! hn
  change 101 ≤ d at hn
  have hp : 0 < d-1 := by linarith only [hn]
  let q := 100/(d-1)
  have hq : q ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by norm_num) hp.le,(div_le_one hp).mpr (by linarith only [hn])⟩
  have hy := blend_mem H.hp.2.1 hz (Pair.centroid_mem H.hp) hq
  apply H.avoids h.hb h.hc hy
  refine ⟨(d*v-s)/(d-1),(d*w-t)/(d-1),div_nonneg h₁ hp.le,div_nonneg h₂ hp.le,?_,?_⟩
  · rw [← add_div,div_eq_iff hp.ne']
    linarith only [hd,congrArg (fun x => d*x) h.unit,hk]
  ext j
  have hg := congrArg (fun x : E => x j) h.avg
  have hh := congrArg (fun x : E => x j) he
  simp only [anchor,blend,q,PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul] at hg hh ⊢
  apply mul_left_cancel₀ hp.ne'
  have hk' : (d-1)*((d*v-s)/(d-1))=d*v-s := mul_div_cancel₀ _ hp.ne'
  have hm' : (d-1)*((d*w-t)/(d-1))=d*w-t := mul_div_cancel₀ _ hp.ne'
  have hn' : (d-1)*(100/(d-1))=100 := mul_div_cancel₀ _ hp.ne'
  linear_combination d*hg - hh - (a j)*hd + (b j)*hk' + (c j)*hm' +
    ((z j - centroid P j)/100)*hn'

lemma Centered.ratio (h : Centered P F a b c u v w) (H : Separator P F M)
    (hz : z ∈ P) (hk : r+s+t=1) (he : r • a + s • b + t • c = z) :
    r < 101*u ∧ s < 101*v ∧ t < 101*w := by
  have hp : max (max (r/u) (s/v)) (t/w) < 101 := by
    rcases le_total (t/w) (max (r/u) (s/v)) with k|k
    · rw [max_eq_left k]
      rcases le_total (s/v) (r/u) with l|l
      · rw [max_eq_left l] at k ⊢
        exact h.max_ratio H hz hk he l k
      rw [max_eq_right l] at k ⊢
      exact h.cycle.max_ratio H hz (by linarith only [hk]) (by rw [← he];abel) k l
    rw [max_eq_right k]
    exact h.cycle.cycle.max_ratio H hz (by linarith only [hk]) (by rw [← he];abel)
      (le_trans (le_max_left _ _) k) (le_trans (le_max_right _ _) k)
  rw [max_lt_iff,max_lt_iff] at hp
  exact ⟨(div_lt_iff₀ h.hu).mp hp.1.1,(div_lt_iff₀ h.hv).mp hp.1.2,
    (div_lt_iff₀ h.hw).mp hp.2⟩

theorem Centered.lower (h : Centered P F a b c u v w) (H : Separator P F M) :
    1/101 < u ∧ 1/101 < v ∧ 1/101 < w := by
  have h₁ := (h.ratio H h.ha.1 (r:=1) (s:=0) (t:=0) (by norm_num) (by simp)).1
  have h₂ := (h.ratio H h.hb.1 (r:=0) (s:=1) (t:=0) (by norm_num) (by simp)).2.1
  have h₃ := (h.ratio H h.hc.1 (r:=0) (s:=0) (t:=1) (by norm_num) (by simp)).2.2
  exact ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₃]⟩

end PentMix.Table.Chord
