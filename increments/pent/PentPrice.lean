import PentOddReserve

/-! A common test for a prefix and either an even or an odd number of remaining copies.
The geometric price has four linear pieces in the three barycentric coordinates. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Reserve
open Pair Slide

variable {P : Set E} {f : E → ℝ} {A : Finset E} {M : ℝ} {n i j k r : ℕ}
  {a b c s : E} {u v w t : ℝ}

theorem cost_bound (h : Gap P n A f M) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hr : 2 ≤ r) (hn : i+j+k+r=n)
    (he : i • a + j • b + k • c + ((r:ℝ)/2) • s = n • centroid P) :
    (n:ℝ) * volume.real (lens P s) < (r:ℝ) * volume.real P := by
  rcases (show (∃ l : ℕ, 0 < l ∧ r=l+l) ∨ (∃ l : ℕ, r=3+l+l) from by
      by_cases h₀ : r%2=0
      · exact .inl ⟨r/2,by omega,by omega⟩
      · exact .inr ⟨(r-3)/2,by omega⟩) with ⟨l,hl,h₁⟩ | ⟨l,h₁⟩
  · have hl' : (r:ℝ) = 2*l := by rw [h₁]; push_cast; ring
    have e : ((r:ℝ)/2) • s = l • s := by
      rw [hl',show 2 * (l:ℝ) / 2 = l by ring,Nat.cast_smul_eq_nsmul]
    rw [e] at he
    rw [hl']
    exact repeat_bound h ha hb hc (i:=i) (j:=j) (k:=k) (s:=s) hl (by omega) he
  · have hl' : (r:ℝ) = 3+2*l := by rw [h₁]; push_cast; ring
    have e : ((r:ℝ)/2) • s = (s+(1/2:ℝ) • s) + l • s := by
      rw [hl',← Nat.cast_smul_eq_nsmul ℝ]
      ext z
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    rw [e,← add_assoc] at he
    rw [hl']
    exact odd_bound h ha hb hc (r:=l) (i:=i) (j:=j) (k:=k) (s:=s) (by omega) he

def Price (x y d : ℝ) : Prop :=
  x+y ≤ d ∧ x-2*y ≤ d ∧ -2*x+y ≤ d ∧ -2*x-2*y ≤ d

private lemma fold_point (hp : IsPentagon P) (ha : a ∈ P) (x : ℝ) :
    ∃ α : ℝ, ∃ p ∈ P, 0 ≤ α ∧ (α=x ∨ α= -2*x) ∧
      ∀ l, α * (p l - centroid P l) = x * (a l - centroid P l) := by
  rcases le_total 0 x with h | h
  · exact ⟨x,a,ha,h,.inl rfl,fun _ => rfl⟩
  refine ⟨-2*x,_,Chord.mate hp ha,by linarith,.inr rfl,?_⟩
  intro l
  simp only [← Nat.cast_smul_eq_nsmul ℝ,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

lemma price_point (hp : IsPentagon P) (ha : a ∈ P) (hb : b ∈ P) {x y d : ℝ}
    (hd : 0 < d) (p : Price x y d) :
    ∃ z ∈ P, ∀ l, d * (z l - centroid P l) =
      x * (a l - centroid P l) + y * (b l - centroid P l) := by
  obtain ⟨α,a',ha',hα,ha₁,ha₂⟩ := fold_point hp ha x
  obtain ⟨β,b',hb',hβ,hb₁,hb₂⟩ := fold_point hp hb y
  have h : α+β ≤ d := by
    obtain ⟨p₁,p₂,p₃,p₄⟩ := p
    rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl <;> linarith
  have hs : α / d + β / d ≤ 1 := by rw [← add_div,div_le_one hd]; exact h
  refine ⟨_,combo hp.2.1 ha' hb' (Pair.centroid_mem hp) (div_nonneg hα hd.le)
    (div_nonneg hβ hd.le) (sub_nonneg.mpr hs) (by ring),?_⟩
  intro l
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  rw [← ha₂ l,← hb₂ l]
  field_simp [hd.ne']
  ring

def Hit (n : ℕ) (u v w : ℝ) (i j k r : ℕ) (t : ℝ) : Prop :=
  i+j+k+r=n ∧ 2 ≤ r ∧ 0 < w ∧ 1/2 ≤ t ∧ t ≤ 2 ∧
    9 * (r:ℝ) ≤ 2 * (n:ℝ) * (2-t)^2 ∧
    Price (k*u-i*w) (k*v-j*w) ((r:ℝ)/2*t*w)

def Covers (n : ℕ) (u v w : ℝ) : Prop :=
  (∃ i j k r t, Hit n u v w i j k r t) ∨
  (∃ i j k r t, Hit n v w u i j k r t) ∨
  (∃ i j k r t, Hit n w u v i j k r t)

theorem no_hit (h : Gap P n A f M) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hs : u+v+w=1) (hg : ∀ l, u * a l + v * b l + w * c l = centroid P l)
    (hit : Hit n u v w i j k r t) : False := by
  obtain ⟨hn,hr,hw,ht,ht',harea,hp⟩ := hit
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  have ht₀ : 0 < t := by linarith
  obtain ⟨z,hz,hz'⟩ := price_point h.hp (h.pts.inside ha) (h.pts.inside hb)
    (show 0 < (r:ℝ)/2*t*w by positivity) hp
  have hn' : (i:ℝ)+j+k+r=n := by exact_mod_cast hn
  have he : i • a + j • b + k • c + ((r:ℝ)/2) • ray P t z = n • centroid P := by
    ext l
    simp only [ray,← Nat.cast_smul_eq_nsmul ℝ,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
    apply mul_left_cancel₀ hw.ne'
    linear_combination (hz' l) + (k:ℝ)*(hg l) - (k:ℝ)*centroid P l*hs + w*centroid P l*hn'
  have hcost := cost_bound h ha hb hc hr hn he
  have hlow := outward h.hp hz (t:=t) ⟨ht,ht'⟩
  linarith only [hcost, mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right harea (measureReal_nonneg (μ:=volume) (s:=P))]

theorem weights_suffice (hp : IsPentagon P) [NeZero n]
    (hh : ∀ u v w : ℝ, 0 ≤ u → u ≤ v → v ≤ w → u+v+w=1 → Covers n u v w) :
    Published P n := by
  by_contra fail
  obtain ⟨A,f,M,h⟩ := gap hp (fun hm => fail ((published_iff hp n).mpr hm))
  obtain ⟨a,ha,b,hb,c,hc,u,v,w,H⟩ := Pair.sort h.pts
  rcases hh u v w H.nonneg H.left H.right H.unit with
      ⟨i,j,k,r,t,p⟩ | ⟨i,j,k,r,t,p⟩ | ⟨i,j,k,r,t,p⟩
  · exact no_hit h ha hb hc H.unit (three_sum H) p
  · exact no_hit h hb hc ha (by linarith only [H.unit])
      (fun l => by linarith only [three_sum H l]) p
  · exact no_hit h hc ha hb (by linarith only [H.unit])
      (fun l => by linarith only [three_sum H l]) p

end PentMix.Table.Reserve
