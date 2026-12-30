import PentTwelve
import PentOddReserve

/-! Five and three entries of the tuple suffice at the lower threshold eleven. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Reserve
open Pair Slide

theorem at_least_eleven {P : Set E} {n : ℕ} (hp : IsPentagon P) (hn : 11 ≤ n) :
    Published P n := by
  by_contra fail
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨A,f,M,h⟩ := gap hp (fun hm => fail ((published_iff hp n).mpr hm))
  obtain ⟨a,ha,b,hb,c,hc,u,v,w,H⟩ := Pair.sort h.pts
  let q : ℝ := (n:ℝ)-3-3/5
  have hn' : (11:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := by unfold q; linarith
  have hv : 0 ≤ v := H.nonneg.trans H.left
  have hw : 0 ≤ w := hv.trans H.right
  have hs : q*u + q*v + q*w = (n:ℝ)-(3:ℕ)-(3/5:ℝ) := by
    rw [← mul_add,← mul_add,H.unit,mul_one]
    norm_num [q]
  rcases round (n:=n) (r:=3) (d:=3/5) (by omega) (by norm_num)
      (mul_nonneg hq H.nonneg) (mul_nonneg hq hv) (mul_nonneg hq hw) hs with
      ⟨i,j,k,hn₀,hi,hj,hk⟩ | ⟨i,j,k,hn₀,hi,hj,hk⟩
  · have hn₁ : (i:ℝ)+j+k+3+2=n := by exact_mod_cast hn₀
    let x := ((5/7:ℝ)*(q*u-i)) • a + ((5/7:ℝ)*(q*v-j)) • b + ((5/7:ℝ)*(q*w-k)) • c
    have hx : x ∈ P := combo hp.2.1 H.va H.vb H.vc
      (by linarith only [hi]) (by linarith only [hj]) (by linarith only [hk])
      (by linarith only [hn₁,hs])
    let s := ray P (14/25) x
    have he : i • a + j • b + k • c + (s + (1/2:ℝ) • s) + (1:ℕ) • s =
        n • centroid P := by
      ext l
      simp only [s,ray,x,q,← Nat.cast_smul_eq_nsmul ℝ, PiLp.smul_apply,PiLp.add_apply,
        smul_eq_mul,Nat.cast_one]
      linear_combination ((n:ℝ)-3-3/5) * (three_sum H l)
    have hi' := odd_bound h ha hb hc (r:=1) (i:=i) (j:=j) (k:=k) (s:=s) (by omega) he
    have hl := outward hp hx (t:=14/25) (by norm_num)
    have hm := mul_le_mul_of_nonneg_right hn'
      (measureReal_nonneg (μ:=volume) (s:=lens P s))
    unfold s at hi' hm
    norm_num at hi' hl
    linarith only [hi',hl,hm,measureReal_nonneg (μ:=volume) (s:=P)]
  · have hn₁ : (i:ℝ)+j+k+3=n := by exact_mod_cast hn₀
    let x := ((5/3:ℝ)*(i-q*u)) • a + ((5/3:ℝ)*(j-q*v)) • b + ((5/3:ℝ)*(k-q*w)) • c
    have hx : x ∈ P := combo hp.2.1 H.va H.vb H.vc
      (by linarith only [hi]) (by linarith only [hj]) (by linarith only [hk])
      (by linarith only [hn₁,hs])
    let y := (1/2:ℝ) • ((3:ℕ) • centroid P - x)
    have hy : y ∈ P := Chord.mate hp hx
    let s := ray P (4/5) y
    have he : i • a + j • b + k • c + (s + (1/2:ℝ) • s) + (0:ℕ) • s =
        n • centroid P := by
      ext l
      simp only [s,ray,y,x,q,← Nat.cast_smul_eq_nsmul ℝ,PiLp.smul_apply,PiLp.add_apply,
        PiLp.sub_apply,smul_eq_mul,Nat.cast_ofNat,Nat.cast_zero]
      linear_combination ((n:ℝ)-3-3/5) * (three_sum H l)
    have hi' := odd_bound h ha hb hc (r:=0) (i:=i) (j:=j) (k:=k) (s:=s) (by omega) he
    have hl := outward hp hy (t:=4/5) (by norm_num)
    have hm := mul_le_mul_of_nonneg_right hn'
      (measureReal_nonneg (μ:=volume) (s:=lens P s))
    unfold s at hi' hm
    norm_num at hi' hl
    linarith only [hi',hl,hm,measureReal_nonneg (μ:=volume) (s:=P)]

open OMA.S_finance_convex_body_complete_mixability in
theorem eleven (K : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) (hb : IsConvexBody K)
    (he : (K.extremePoints ℝ).ncard = 5) (hn : 11 ≤ n) :
    CompletelyMixable n (OMA.S_finance_convex_body_complete_mixability.uniformOn K) :=
  at_least_eleven ⟨hb.1,hb.2.1,hb.2.2,he⟩ hn

end PentMix.Table.Reserve
