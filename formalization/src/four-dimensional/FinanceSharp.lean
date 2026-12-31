import FinanceDirections

/-! The all-count corollary from the existing symmetric-body proof. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace FinanceSharp
open FinanceSym3 FinanceDirections
variable {d m : ℕ}

/-- Auxiliary algebra for finite zero-sum configurations on the unit sphere. -/
def Balanced (n : ℕ) : Prop :=
  ∃ u : Fin n → Direction, (∑ i, (u i).a) = 0 ∧
    (∑ i, (u i).b) = 0 ∧ (∑ i, (u i).c) = 0

def push {n : ℕ} (a : Direction) (u : Fin n → Direction) : Fin (n+1) → Direction :=
  Fin.cons a u

lemma sum_push {n : ℕ} (f : Direction → ℝ) (a : Direction) (u : Fin n → Direction) :
    (∑ i, f (push a u i)) = f a + ∑ i, f (u i) := by
  rw [Fin.sum_univ_succ]
  simp [push]

lemma Balanced.add_two {n : ℕ} (h : Balanced n) : Balanced (n+2) := by
  obtain ⟨u,ha,hb,hc⟩ := h
  let y : Direction := ⟨-1,0,0,by norm_num⟩
  refine ⟨push axisX (push y u),?_,?_,?_⟩
  · rw [sum_push Direction.a,sum_push Direction.a,ha]
    norm_num [axisX,y]
  · rw [sum_push Direction.b,sum_push Direction.b,hb]
    norm_num [axisX,y]
  · rw [sum_push Direction.c,sum_push Direction.c,hc]
    norm_num [axisX,y]

lemma balanced_three : Balanced 3 := by
  let b := Real.sqrt (3/4)
  have hb : b^2 = 3/4 := Real.sq_sqrt (by norm_num)
  let u : Fin 3 → Direction :=
    ![axisX,⟨-(1/2),b,0,by rw [hb]; norm_num⟩,⟨-(1/2),-b,0,by rw [neg_sq b,hb]; norm_num⟩]
  refine ⟨u,?_,?_,?_⟩ <;> rw [Fin.sum_univ_three]
  · change (1:ℝ) + -(1/2) + -(1/2) = 0
    norm_num
  · change 0 + b + -b = 0
    ring
  · change (0:ℝ) + 0 + 0 = 0
    norm_num

lemma balanced_all (n : ℕ) (hn : 2 ≤ n) : Balanced n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : n = 2
    · subst n
      have hz : Balanced 0 := ⟨fun _ => axisX, by simp⟩
      exact hz.add_two
    by_cases h3 : n = 3
    · subst n
      exact balanced_three
    obtain ⟨k,hk,rfl⟩ : ∃ k, 2 ≤ k ∧ n = k+2 := ⟨n-2,by omega,by omega⟩
    exact (ih k (by omega) hk).add_two

/-- The three-copy theorem extends to every number of copies at least two. -/
theorem all_counts {K : Set (V d)} (hK : IsConvexBody K)
    (hs : ∀ x, x ∈ K ↔ -x ∈ K) (n : ℕ) (hn : 2 ≤ n) :
    ∃ μ : Measure (Fin n → V d), IsProbabilityMeasure μ ∧
      (∀ i, μ.map (fun x => x i) = uniformOn K) ∧ ∀ᵐ x ∂μ, ∑ i, x i = 0 := by
  obtain ⟨u,ha,hb,hc⟩ := balanced_all n hn
  exact finite_directions hK hs u ha hb hc

end FinanceSharp
end
