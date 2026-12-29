import PCompute

/- At count five only three possible patterns of rounded contact
weights are needed for the sufficient test below. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Pair
variable {P : Set E} {A : Finset E} {a b c : E} {u v w : ℝ}

structure Aligned (P : Set E) (a b c : E) (u v w : ℝ) : Prop where
  va : a ∈ P
  vb : b ∈ P
  vc : c ∈ P
  nonneg : 0 ≤ u
  left : u ≤ v
  right : v ≤ w
  unit : u+v+w=1
  avg : u • a + v • b + w • c = centroid P

lemma sort (h : Contacts P A) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ u v w, Aligned P a b c u v w := by
  have hn : (A:Set E).Nonempty := by
    by_contra! he
    have hu := h.span
    rw [he,convexHull_empty] at hu
    exact hu
  obtain ⟨z,r,hz,hr,hc⟩ := finite_hull (m:=3)
    (by rw [finrank_euclideanSpace_fin]) hn h.span
  have he := hr.2
  rw [Fin.sum_univ_three] at he hc
  have va (i) : z i ∈ P := h.inside (hz i)
  have order : (r 0 ≤ r 1 ∧ r 1 ≤ r 2) ∨ (r 0 ≤ r 2 ∧ r 2 ≤ r 1) ∨
      (r 1 ≤ r 0 ∧ r 0 ≤ r 2) ∨ (r 1 ≤ r 2 ∧ r 2 ≤ r 0) ∨
      (r 2 ≤ r 0 ∧ r 0 ≤ r 1) ∨ (r 2 ≤ r 1 ∧ r 1 ≤ r 0) := by
    rcases le_total (r 0) (r 1) with h₁|h₁
    · rcases le_total (r 1) (r 2) with h₂|h₂
      · exact .inl ⟨h₁,h₂⟩
      rcases le_total (r 0) (r 2) with h₃|h₃
      · exact .inr (.inl ⟨h₃,h₂⟩)
      exact .inr (.inr (.inr (.inr (.inl ⟨h₃,h₁⟩))))
    rcases le_total (r 0) (r 2) with h₂|h₂
    · exact .inr (.inr (.inl ⟨h₁,h₂⟩))
    rcases le_total (r 1) (r 2) with h₃|h₃
    · exact .inr (.inr (.inr (.inl ⟨h₃,h₂⟩)))
    exact .inr (.inr (.inr (.inr (.inr ⟨h₃,h₁⟩))))
  rcases order with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · exact ⟨_,hz 0,_,hz 1,_,hz 2,_,_,_,va 0,va 1,va 2,hr.1 0,l,r,he,hc⟩
  · exact ⟨_,hz 0,_,hz 2,_,hz 1,_,_,_,va 0,va 2,va 1,hr.1 0,l,r,
      by linarith only [he],by rw [← hc];abel⟩
  · exact ⟨_,hz 1,_,hz 0,_,hz 2,_,_,_,va 1,va 0,va 2,hr.1 1,l,r,
      by linarith only [he],by rw [← hc];abel⟩
  · exact ⟨_,hz 1,_,hz 2,_,hz 0,_,_,_,va 1,va 2,va 0,hr.1 1,l,r,
      by linarith only [he],by rw [← hc];abel⟩
  · exact ⟨_,hz 2,_,hz 0,_,hz 1,_,_,_,va 2,va 0,va 1,hr.1 2,l,r,
      by linarith only [he],by rw [← hc];abel⟩
  exact ⟨_,hz 2,_,hz 1,_,hz 0,_,_,_,va 2,va 1,va 0,hr.1 2,l,r,
    by linarith only [he],by rw [← hc];abel⟩

def triple (P : Set E) (x y z : E) := 5 • centroid P - (x+y+z)

def Trio (P : Set E) (a b c : E) (s t r : E) :=
  (s = triple P a b c ∧ t = triple P b b c ∧ r = triple P c b c) ∨
  (s = triple P a c c ∧ t = triple P b c c ∧ r = triple P c c c) ∨
  (s = triple P b c c ∧ t = triple P a c c ∧ r = triple P a b c)

lemma three_sum (h : Aligned P a b c u v w) (i : Fin 2) :
    u*a i + v*b i + w*c i = centroid P i := by
  have he := congrArg (fun x : E => x i) h.avg
  simpa only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using he

def Encloses (P : Set E) (s t r : E) :=
  ∃ l j k : ℝ, 0 ≤ l ∧ 0 ≤ j ∧ 0 ≤ k ∧ l+j+k=1 ∧
    l • s + j • t + k • r = (2:ℕ) • centroid P

lemma Aligned.trio (h : Aligned P a b c u v w) :
    ∃ s t r, Trio P a b c s t r ∧ Encloses P s t r := by
  have h₀ := h.nonneg
  have h₁ := h.left
  have h₂ := h.right
  have h₃ := h.unit
  rcases le_total (1/3) v with h₄|h₄
  · refine ⟨_,_,_,.inl ⟨rfl,rfl,rfl⟩,3*u,3*v-1,3*w-1,by linarith,by linarith,
      by linarith,by linarith,?_⟩
    ext i
    simp only [triple,← Nat.cast_smul_eq_nsmul ℝ,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,
      smul_eq_mul,Nat.cast_ofNat]
    linear_combination (3*(5*centroid P i-b i-c i))*h₃ - 3*(three_sum h i)
  rcases le_total (2/3) w with h₅|h₅
  · refine ⟨_,_,_,.inr (.inl ⟨rfl,rfl,rfl⟩),3*u,3*v,3*w-2,by linarith,by linarith,
      by linarith,by linarith,?_⟩
    ext i
    simp only [triple,← Nat.cast_smul_eq_nsmul ℝ,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,
      smul_eq_mul,Nat.cast_ofNat]
    linear_combination (3*(5*centroid P i-2*c i))*h₃ - 3*(three_sum h i)
  refine ⟨_,_,_,.inr (.inr ⟨rfl,rfl,rfl⟩),1-3*u,1-3*v,2-3*w,by linarith,
    by linarith,by linarith,by linarith,?_⟩
  ext i
  simp only [triple,← Nat.cast_smul_eq_nsmul ℝ,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,
    smul_eq_mul,Nat.cast_ofNat]
  linear_combination (-3*(5*centroid P i-a i-b i-2*c i))*h₃ - 3*(three_sum h i)

end PentMix.Pair
