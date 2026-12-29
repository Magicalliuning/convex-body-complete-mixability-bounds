import MeshGrid
noncomputable section
namespace PentMix.Table.Mesh
open Skip

variable {z : Par} {n m : ℕ}

def integerWitness (z : Par) (n m : ℕ) :=
  ∃ w : Label m → ℤ, Certificate z n m (fun i => (w i : ℝ))

theorem round_up (hz : z ∈ strict) {h : Label m → ℝ} (hc : Certificate z n m h) :
    integerWitness z n m := by
  let s := ∑ i : Label m, (fan z i.1).area
  let t : ℝ := s + 1
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => (positive hz i.1).le
  have ht : 0 ≤ t := add_nonneg hs zero_le_one
  let w (i : Label m) := ⌈t*h i⌉
  refine ⟨w,?_,?_⟩
  · have he (i : Label m) :
        (fan z i.1).area * (w i:ℝ) ≤ t*((fan z i.1).area*h i) + (fan z i.1).area := by
      have h₁ : (w i:ℝ) ≤ t*h i + 1 := (Int.ceil_lt_add_one _).le
      linarith only [mul_le_mul_of_nonneg_left h₁ (positive hz i.1).le]
    have h₂ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i)
    rw [Finset.sum_add_distrib,← Finset.mul_sum] at h₂
    change total z (fun i => (w i:ℝ)) ≤ t*total z h + s at h₂
    have hw : t=s+1 := rfl
    linarith only [h₂,hw,mul_le_mul_of_nonneg_left hc.1 ht]
  intro j hj
  have he (i : Fin n) : t*h (j i) ≤ (w (j i):ℝ) := Int.le_ceil _
  have h₂ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i)
  rw [← Finset.mul_sum] at h₂
  exact (mul_nonneg ht (hc.2 j hj)).trans h₂

theorem integer_iff (hz : z ∈ strict) :
    integerWitness z n m ↔ ¬ passes z n m := by
  rw [fails_iff]
  constructor
  · rintro ⟨_,hw⟩
    exact ⟨_,hw⟩
  rintro ⟨_,hh⟩
  exact round_up hz hh

def tally (n N : ℕ) := count N {z | z ∈ strict ∧ integerWitness z n (Nat.log 4 N)}

lemma tally_eq (n N : ℕ) : tally n N = numRejected n N := by
  unfold tally numRejected
  congr 1
  ext z
  change (z ∈ strict ∧ integerWitness z n (Nat.log 4 N)) ↔
    (z ∈ strict ∧ ∃ h : Label (Nat.log 4 N) → ℝ, Certificate z n (Nat.log 4 N) h)
  exact and_congr_right fun hz => (integer_iff hz).trans (fails_iff _ _ _)

theorem failure_iff_integer : ¬ AllPentagons ↔
    ∃ n N : ℕ, 3 ≤ n ∧ n ≤ 5 ∧ 0 < N ∧ ∃ j : Grid N,
      site j ∈ strict ∧ integerWitness (site j) n (Nat.log 4 N) := by
  rw [one_witness]
  apply exists_congr
  intro n
  apply exists_congr
  intro N
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine exists_congr fun j => ?_
  unfold rejected
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun hz => ((integer_iff hz).trans (fails_iff _ _ _)).symm

theorem integer_density : ¬ AllPentagons ↔ ∃ n K : ℕ, 3 ≤ n ∧ n ≤ 5 ∧ 0 < K ∧
    ∀ N : ℕ, K ≤ N → (N/K)^4 ≤ tally n N := by
  simp only [tally_eq]
  exact density

theorem integer_threshold : AllPentagons ↔ ∀ n : ℕ, 3 ≤ n → n ≤ 5 →
    ∀ K : ℕ, 0 < K → ∃ N : ℕ, K ≤ N ∧ tally n N < (N/K)^4 := by
  simp only [tally_eq]
  exact threshold

end PentMix.Table.Mesh
