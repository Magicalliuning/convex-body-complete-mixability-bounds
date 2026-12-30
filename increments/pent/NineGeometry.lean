import NineRound
import NineMoment

/-! All counts from nine onward. If one reserve of four cannot be used, three further
candidate sums in a common affine chart contradict the first moment. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Nine
open Pair Slide Reserve Normalize

variable {P : Set E} {A : Finset E} {a b c : E} {u v w : ℝ}
    {n i j k : ℕ}

lemma excluded (h : Scarce P n A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    {r : ℕ} {x y t : ℝ} (h₂ : 2 ≤ r) (h₄ : r ≤ 4) (hn : i+j+k+r=n)
    (ht : t ∈ Icc (1/2:ℝ) 2) (hd : 9*(r:ℝ) ≤ 2*(35/4)*(2-t)^2)
    (he : i • a + j • b + k • c + ((r:ℝ)/2) • ray P t (point P a b x y) =
      n • centroid P) : x ∉ sec P a b y := by
  intro hx
  have hx' : point P a b x y ∈ P := hx
  have hp := h.loss a ha b hb c hc i j k r h₂ h₄ hn _ he
  have hl := outward h.hp hx' ht
  linarith only [hp,hl,mul_le_mul_of_nonneg_right hd
    (measureReal_nonneg (μ:=volume) (s:=P))]

lemma refute (h : Scarce P n A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (h₀ : u+v+w=1) (hg : ∀ l, u*a l + v*b l + w*c l = centroid P l)
    (hi : 0 < i) (hj : 0 < j) (e : Excess n u v w i j k) : False := by
  obtain ⟨l,p₀,q₀,hn,hp₀,hq₀,hbnd₀,ei,ej,ek⟩ := e
  let p := p₀*200/197
  let q := q₀*200/197
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hbnd : p+q ≤ 177/200 := by unfold p q; linarith only [hbnd₀]
  have hn' : (i:ℝ)+j+k+2=n := by exact_mod_cast hn
  have hl : l+p₀+q₀+2=n := by
    linarith only [hn',ei,ej,ek,congrArg (fun x => l*x) h₀]
  have H (d : Fin 2) : (i:ℝ)*a d + j*b d + k*c d =
      ((n:ℝ)-2-(197/200)*(p+q))*centroid P d + (197/200)*(p*a d + q*b d) := by
    unfold p q
    linear_combination (a d)*ei + (b d)*ej + (c d)*ek + l*(hg d) + centroid P d*hl
  have hn₁ : -p ∉ sec P a b (-(p+q)) := by
    apply excluded h ha hb hc (i:=i) (j:=j) (k:=k) (r:=2) (t:=197/200) (by decide) (by decide)
      (by omega) (by norm_num) (by norm_num)
    ext d
    simp only [ray,point,frame_xy,← Nat.cast_smul_eq_nsmul ℝ,PiLp.add_apply,PiLp.smul_apply,
      PiLp.sub_apply,smul_eq_mul,Nat.cast_ofNat]
    linear_combination H d
  have hlo : 1/2 < p+q := by
    by_contra! h'
    have hm : point P a b (-p) (-(p+q)) =
        (2*p) • ((1/2:ℝ) • ((3:ℕ) • centroid P-a)) +
        (2*q) • ((1/2:ℝ) • ((3:ℕ) • centroid P-b)) +
        (1-2*(p+q)) • centroid P := by
      rw [point,frame_xy]
      ext d
      simp only [← Nat.cast_smul_eq_nsmul ℝ,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,
        smul_eq_mul,Nat.cast_ofNat]
      ring
    apply hn₁
    change point P a b (-p) (-(p+q)) ∈ P
    rw [hm]
    exact combo h.hp.2.1 (Chord.mate h.hp (h.pts.inside ha))
      (Chord.mate h.hp (h.pts.inside hb)) (Pair.centroid_mem h.hp)
      (by positivity) (by positivity) (by linarith) (by ring)
  have hmiss : Miss P a b p q := by
    refine ⟨h.hp,h.pts.inside ha,h.pts.inside hb,hp,hq,hlo,hbnd,hn₁,?_,?_⟩
    · apply excluded h ha hb hc (i:=i) (j:=j-1) (k:=k) (r:=3) (t:=227/300) (by decide) (by decide)
        (by omega) (by norm_num) (by norm_num)
      ext d
      simp only [ray,point,frame_xy,← Nat.cast_smul_eq_nsmul ℝ,PiLp.add_apply,PiLp.smul_apply,
        PiLp.sub_apply,smul_eq_mul,Nat.cast_ofNat,Nat.cast_sub hj,Nat.cast_one]
      linear_combination H d
    · apply excluded h ha hb hc (i:=i-1) (j:=j) (k:=k) (r:=3) (t:=227/300) (by decide) (by decide)
        (by omega) (by norm_num) (by norm_num)
      ext d
      simp only [ray,point,frame_xy,← Nat.cast_smul_eq_nsmul ℝ,PiLp.add_apply,PiLp.smul_apply,
        PiLp.sub_apply,smul_eq_mul,Nat.cast_ofNat,Nat.cast_sub hi,Nat.cast_one]
      linear_combination H d
  exact hmiss.impossible

theorem area_alternative (hN : 9 ≤ n) (h : Scarce P n A) : False := by
  obtain ⟨a,ha,b,hb,c,hc,u,v,w,H⟩ := Pair.sort h.pts
  have hu := H.nonneg
  have hv := hu.trans H.left
  have hw := hv.trans H.right
  let q := (n:ℝ)-2-87/100
  have hq : 0 < q := by
    unfold q
    linarith [show (9:ℝ) ≤ n by exact_mod_cast hN]
  have hs : q*u+q*v+q*w=(n:ℝ)-(2:ℕ)-87/100 := by
    rw [← mul_add,← mul_add,H.unit,mul_one]
    norm_num [q]
  rcases strict_round (n:=n) (r:=2) (d:=87/100) (by omega) (by norm_num)
      (mul_nonneg hq.le hu) (mul_nonneg hq.le hv) (mul_nonneg hq.le hw) hs with
      ⟨i,j,k,h₀,hi,hj,hk⟩ | ⟨i,j,k,h₀,h₁,h₂,h₃,hi,hj,hk⟩
  · exact no_round_down h ha hb hc H (i:=i) (j:=j) (k:=k) (by omega) hi hj hk
  rcases choose_pivot hu H.left H.right H.unit (i:=i) (j:=j) (k:=k) h₀ hi hj hk
      with e|e|e
  · exact refute h ha hb hc H.unit (three_sum H) h₁ h₂ e
  · exact refute h hb hc ha (by linarith only [H.unit])
      (fun l => by linarith only [three_sum H l]) h₂ h₃ e
  · exact refute h hc ha hb (by linarith only [H.unit])
      (fun l => by linarith only [three_sum H l]) h₃ h₁ e

/-- At n = 9 the area is at least 36/35 times the minimum needed for uniform marginals. -/
theorem reserve_exists (hp : IsPentagon P) (hN : 9 ≤ n) (h : Contacts P A) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ i j k r : ℕ, 2 ≤ r ∧ r ≤ 4 ∧ i+j+k+r=n ∧
      ∃ s : E, i • a + j • b + k • c + ((r:ℝ)/2) • s = n • centroid P ∧
        (r:ℝ) * volume.real P ≤ (35/4:ℝ) * volume.real (lens P s) := by
  by_contra! hn
  exact area_alternative hN ⟨hp,h,hn⟩

end PentMix.Table.Nine
