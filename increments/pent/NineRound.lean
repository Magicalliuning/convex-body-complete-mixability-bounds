import PentNineBudget

/-! Round contact multiplicities once. When all three have to be rounded up,
increase the common scale until one excess becomes zero. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Nine
open Pair Reserve

theorem strict_round {n r : ℕ} {d : ℝ} (hn : r+2 ≤ n) (hd : d < 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (he : u+v+w = (n:ℝ)-r-d) :
    (∃ i j k : ℕ, i+j+k+r+2=n ∧ (i:ℝ) ≤ u ∧ (j:ℝ) ≤ v ∧ (k:ℝ) ≤ w) ∨
    (∃ i j k : ℕ, i+j+k+r=n ∧ 0 < i ∧ 0 < j ∧ 0 < k ∧ u ≤ (i:ℝ) ∧ v ≤ (j:ℝ) ∧ w ≤ (k:ℝ)) := by
  let a := ⌊u⌋₊
  let b := ⌊v⌋₊
  let c := ⌊w⌋₊
  have ha : u < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have hb : v < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have hc : w < (c:ℝ)+1 := Nat.lt_floor_add_one _
  have h₀ : n < a+b+c+r+4 := by
    have h : (n:ℝ) < (a:ℝ)+b+c+r+4 := by linarith
    exact_mod_cast h
  by_cases hh : a+b+c+r+2 < n
  · exact .inr ⟨a+1,b+1,c+1,by omega,by omega,by omega,by omega,by push_cast; exact ha.le,
      by push_cast; exact hb.le,by push_cast; exact hc.le⟩
  let i := min a (n-r-2)
  let j := min b (n-r-2-i)
  let k := n-r-2-i-j
  have hi : i ≤ a := min_le_left _ _
  have hj : j ≤ b := min_le_left _ _
  have hk : k ≤ c := by unfold k j i; omega
  refine .inl ⟨i,j,k,by unfold k j i; omega,?_,?_,?_⟩
  · exact (Nat.cast_le.mpr hi).trans (Nat.floor_le hu)
  · exact (Nat.cast_le.mpr hj).trans (Nat.floor_le hv)
  · exact (Nat.cast_le.mpr hk).trans (Nat.floor_le hw)

def Excess (n : ℕ) (u v w : ℝ) (i j k : ℕ) : Prop :=
  ∃ l p q : ℝ, i+j+k+2=n ∧ 0 ≤ p ∧ 0 ≤ q ∧ p+q ≤ 87/100 ∧
    (i:ℝ) = l*u+p ∧ (j:ℝ) = l*v+q ∧ (k:ℝ) = l*w

lemma pivot_excess {u v w : ℝ} {n i j k : ℕ}
    (hs : u+v+w=1) (hw : 0 < w)
    (hn : i+j+k+2=n) (hk : ((n:ℝ)-2-87/100)*w ≤ (k:ℝ))
    (ha : (k:ℝ)*u ≤ i*w) (hb : (k:ℝ)*v ≤ j*w) : Excess n u v w i j k := by
  let l := (k:ℝ)/w
  have hl : ((n:ℝ)-2-87/100) ≤ l := (le_div_iff₀ hw).mpr hk
  have he : l*w = k := div_mul_cancel₀ _ hw.ne'
  have h₁ : l*u ≤ i := by
    unfold l
    rw [div_mul_eq_mul_div,div_le_iff₀ hw]
    exact ha
  have h₂ : l*v ≤ j := by
    unfold l
    rw [div_mul_eq_mul_div,div_le_iff₀ hw]
    exact hb
  have hn' : (i:ℝ)+j+k+2=n := by exact_mod_cast hn
  refine ⟨l,(i:ℝ)-l*u,(j:ℝ)-l*v,hn,sub_nonneg.mpr h₁,sub_nonneg.mpr h₂,?_,
    by ring,by ring,he.symm⟩
  linarith only [he,hn',hl,congrArg (fun x => l*x) hs]

lemma choose_pivot {u v w : ℝ} {n i j k : ℕ}
    (hu : 0 ≤ u) (hv : u ≤ v) (hw : v ≤ w) (hs : u+v+w=1)
    (hn : i+j+k+2=n) (hi : ((n:ℝ)-2-87/100)*u ≤ (i:ℝ))
    (hj : ((n:ℝ)-2-87/100)*v ≤ (j:ℝ)) (hk : ((n:ℝ)-2-87/100)*w ≤ (k:ℝ)) :
    Excess n u v w i j k ∨ Excess n v w u j k i ∨ Excess n w u v k i j := by
  have hw' : 0 < w := by linarith
  have ht : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have ht' : (0:ℝ) ≤ j := Nat.cast_nonneg _
  by_cases ha : (k:ℝ)*u ≤ i*w
  · by_cases hb : (k:ℝ)*v ≤ j*w
    · exact .inl (pivot_excess hs hw' hn hk ha hb)
    · push Not at hb
      have hv' : 0 < v := lt_of_not_ge fun hz =>
        hb.not_ge ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hz).trans
          (mul_nonneg ht' hw'.le))
      refine .inr (.inr (pivot_excess (by linarith) hv' (by omega) hj hb.le ?_))
      apply le_of_mul_le_mul_right _ hw'
      linarith only [mul_le_mul_of_nonneg_right hb.le hu,mul_le_mul_of_nonneg_right ha hv'.le]
  · push Not at ha
    have hu' : 0 < u := lt_of_not_ge fun hz =>
      ha.not_ge ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hz).trans
        (mul_nonneg ht hw'.le))
    rcases le_total ((i:ℝ)*v) (j*u) with hb|hb
    · exact .inr (.inl (pivot_excess (by linarith) hu' (by omega) hi hb ha.le))
    · refine .inr (.inr (pivot_excess (by linarith) (hu'.trans_le hv) (by omega) hj ?_ hb))
      apply le_of_mul_le_mul_right _ hu'
      linarith only [mul_le_mul_of_nonneg_right hb hw'.le,
        mul_le_mul_of_nonneg_right ha.le (hu.trans hv)]

lemma no_round_down {P : Set E} {A : Finset E} {u v w : ℝ}
    {a b c : E} {n i j k : ℕ} (h : Scarce P n A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (H : Aligned P a b c u v w) (hn : i+j+k+4=n)
    (hi : (i:ℝ) ≤ ((n:ℝ)-2-87/100)*u) (hj : (j:ℝ) ≤ ((n:ℝ)-2-87/100)*v) (hk : (k:ℝ) ≤ ((n:ℝ)-2-87/100)*w) :
    False := by
  let x := (100/113*(((n:ℝ)-2-87/100)*u-i)) • a + (100/113*(((n:ℝ)-2-87/100)*v-j)) • b +
    (100/113*(((n:ℝ)-2-87/100)*w-k)) • c
  have hn' : (i:ℝ)+j+k+4=n := by exact_mod_cast hn
  have hx : x ∈ P := combo h.hp.2.1 H.va H.vb H.vc (by linarith only [hi])
    (by linarith only [hj]) (by linarith only [hk]) (by linarith only [hn',congrArg (fun z => ((n:ℝ)-2-87/100)*z) H.unit])
  have he : i • a + j • b + k • c + ((4:ℝ)/2) • Slide.ray P (113/200) x =
      n • centroid P := by
    ext l
    simp only [x,Slide.ray,← Nat.cast_smul_eq_nsmul ℝ, PiLp.smul_apply,PiLp.add_apply,
      smul_eq_mul]
    linear_combination (((n:ℝ)-2-87/100)) * (three_sum H l)
  have ht := h.loss a ha b hb c hc i j k 4 (by decide) le_rfl hn
    (Slide.ray P (113/200) x) (by simpa using he)
  have hlow := Slide.outward h.hp hx (t:=113/200) (by norm_num)
  norm_num at ht hlow
  linarith only [ht,hlow,measureReal_nonneg (μ:=volume) (s:=P)]

end PentMix.Table.Nine
