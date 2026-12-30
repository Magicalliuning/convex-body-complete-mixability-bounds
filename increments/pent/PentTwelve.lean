import PentReserve

/-! Rounding three contact weights at one common height. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Reserve
open Pair Slide

variable {P : Set E} {n : ℕ} {u v w : ℝ}

/-- The same three floors give either a prefix of length n-r-2 with positive
residual coefficients or, after rounding up, one of length n-r with negative ones. -/
theorem round {r : ℕ} {d : ℝ} (hn : r+2 ≤ n) (hd : d < 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (he : u+v+w = (n:ℝ)-r-d) :
    (∃ i j k : ℕ, i+j+k+r+2=n ∧ (i:ℝ) ≤ u ∧ (j:ℝ) ≤ v ∧ (k:ℝ) ≤ w) ∨
    (∃ i j k : ℕ, i+j+k+r=n ∧ u ≤ (i:ℝ) ∧ v ≤ (j:ℝ) ∧ w ≤ (k:ℝ)) := by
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
  · exact .inr ⟨a+1,b+1,c+1,by omega,by push_cast; exact ha.le,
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

theorem at_least_twelve (hp : IsPentagon P) (hn : 12 ≤ n) :
    Published P n := by
  by_contra fail
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨A,f,M,h⟩ := gap hp (fun hm => fail ((published_iff hp n).mpr hm))
  obtain ⟨a,ha,b,hb,c,hc,u,v,w,H⟩ := Pair.sort h.pts
  let q : ℝ := (n:ℝ)-5/2
  have hn' : (12:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := by unfold q; linarith
  have hv : 0 ≤ v := H.nonneg.trans H.left
  have hw : 0 ≤ w := hv.trans H.right
  have hs : q*u + q*v + q*w = (n:ℝ)-(2:ℕ)-(1/2:ℝ) := by
    rw [← mul_add,← mul_add,H.unit,mul_one]
    unfold q
    push_cast
    ring
  rcases round (n:=n) (r:=2) (d:=1/2) (by omega) (by norm_num) (mul_nonneg hq H.nonneg) (mul_nonneg hq hv)
      (mul_nonneg hq hw) hs with
      ⟨i,j,k,hn₀,hi,hj,hk⟩ | ⟨i,j,k,hn₀,hi,hj,hk⟩
  · have hn₁ : (i:ℝ)+j+k+2+2=n := by exact_mod_cast hn₀
    let x := ((2/3:ℝ)*(q*u-i)) • a + ((2/3:ℝ)*(q*v-j)) • b + ((2/3:ℝ)*(q*w-k)) • c
    have hx : x ∈ P := combo hp.2.1 H.va H.vb H.vc
      (by linarith only [hi]) (by linarith only [hj]) (by linarith only [hk])
      (by linarith only [hn₁,hs])
    have he : i • a + j • b + k • c + (2:ℕ) • ray P (3/4) x = n • centroid P := by
      ext l
      simp only [ray,x,q,← Nat.cast_smul_eq_nsmul ℝ, PiLp.smul_apply,PiLp.add_apply,
        smul_eq_mul,Nat.cast_ofNat]
      linear_combination ((n:ℝ)-5/2) * (three_sum H l)
    have hi' := repeat_bound h ha hb hc (by decide : 0 < (2:ℕ)) hn₀ he
    have hl := outward hp hx (t:=3/4) (by norm_num)
    have hm := mul_le_mul_of_nonneg_right hn'
      (measureReal_nonneg (μ:=volume) (s:=lens P (ray P (3/4) x)))
    norm_num at hi' hl
    linarith only [hi',hl,hm,measureReal_nonneg (μ:=volume) (s:=P)]
  · have hn₁ : (i:ℝ)+j+k+1+1=n := by exact_mod_cast hn₀
    let x := ((2:ℝ)*(i-q*u)) • a + ((2:ℝ)*(j-q*v)) • b + ((2:ℝ)*(k-q*w)) • c
    have hx : x ∈ P := combo hp.2.1 H.va H.vb H.vc
      (by linarith only [hi]) (by linarith only [hj]) (by linarith only [hk])
      (by linarith only [hn₁,hs])
    let y := (1/2:ℝ) • ((3:ℕ) • centroid P - x)
    have hy : y ∈ P := Chord.mate hp hx
    have he : i • a + j • b + k • c + (1:ℕ) • ray P 1 y = n • centroid P := by
      ext l
      simp only [ray,y,x,q,← Nat.cast_smul_eq_nsmul ℝ,PiLp.smul_apply,PiLp.add_apply,
        PiLp.sub_apply,smul_eq_mul,Nat.cast_ofNat,Nat.cast_one]
      linear_combination ((n:ℝ)-5/2) * (three_sum H l)
    have hi' := repeat_bound h ha hb hc (by decide : 0 < (1:ℕ)) hn₀ he
    have hl := outward hp hy (t:=1) (by norm_num)
    have hm := mul_le_mul_of_nonneg_right hn'
      (measureReal_nonneg (μ:=volume) (s:=lens P (ray P 1 y)))
    norm_num at hi' hl
    linarith only [hi',hl,hm,measureReal_nonneg (μ:=volume) (s:=P)]

open OMA.S_finance_convex_body_complete_mixability in
theorem twelve (K : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) (hb : IsConvexBody K)
    (he : (K.extremePoints ℝ).ncard = 5) (hn : 12 ≤ n) :
    CompletelyMixable n (OMA.S_finance_convex_body_complete_mixability.uniformOn K) :=
  at_least_twelve ⟨hb.1,hb.2.1,hb.2.2,he⟩ hn

end PentMix.Table.Reserve
