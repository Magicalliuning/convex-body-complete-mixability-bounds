import MeshHeight

/- With a bounded integer alphabet, every test at fixed N is a finite
enumeration. Neither the depth nor the coefficient bound is a second
independent search parameter. -/
noncomputable section
open Set
namespace PentMix.Table.Mesh
open Skip

def hits (n N : ℕ) : Set Par :=
  {z | z ∈ strict ∧ SmallWitness z n (Nat.log 4 N) (Nat.log 4 N)}

def hitsCount (n N : ℕ) := count N (hits n N)

theorem bounded_density : ¬ AllPentagons ↔ ∃ n K : ℕ, 3 ≤ n ∧ n ≤ 5 ∧ 0 < K ∧
    ∀ N : ℕ, K ≤ N → (N/K)^4 ≤ hitsCount n N := by
  constructor
  · intro H
    obtain ⟨n,h₁,h₂,z,hz⟩ := open_failure.mp H
    obtain ⟨f,hf⟩ := common_test hz
    obtain ⟨U,ho,hu,hs,B,M,hM⟩ := height_patch hf
    obtain ⟨K,hk,hc⟩ := grid_many ho ⟨z,hu,hz.1⟩
    refine ⟨n,max K (4^(max B M)),h₁,h₂,hk.trans_le (le_max_left _ _),?_⟩
    intro N hN
    have hkn := (le_max_left _ _).trans hN
    have hm := Nat.le_log_of_pow_le (show 1<4 by decide) ((le_max_right _ _).trans hN)
    have he : N/(max K (4^(max B M))) ≤ N/K := Nat.div_le_div_left (le_max_left _ _) hk
    refine (Nat.pow_le_pow_left he _).trans ((hc N hkn).trans (count_mono ?_ N))
    intro w hw
    exact ⟨hs hw,(hM _ ((le_max_right B M).trans hm) w hw).mono ((le_max_left B M).trans hm)⟩
  rintro ⟨n,K,hn,hm,hk,h⟩ H
  have _ : NeZero n := ⟨by omega⟩
  have h₀ : 0 < count K (hits n K) :=
    (pow_pos (Nat.div_pos le_rfl hk) 4).trans_le (h K le_rfl)
  obtain ⟨z,hz,hc⟩ := count_zero h₀
  obtain ⟨hp,hf⟩ := SmallWitness.refutes hz hc
  exact hf ((published_iff hp n).mpr (all_iff.mp H _ hp n hn))

theorem bounded_single : ¬ AllPentagons ↔
    ∃ n N : ℕ, 3 ≤ n ∧ n ≤ 5 ∧ 0 < N ∧ ∃ j : Grid N, site j ∈ hits n N := by
  constructor
  · intro h
    obtain ⟨n,K,hn,hm,hk,h⟩ := bounded_density.mp h
    have h₀ : 0 < count K (hits n K) :=
      (pow_pos (Nat.div_pos le_rfl hk) 4).trans_le (h K le_rfl)
    classical
    obtain ⟨j,hj⟩ := Finset.card_pos.mp h₀
    exact ⟨n,K,hn,hm,hk,j,(Finset.mem_filter.mp hj).2⟩
  rintro ⟨n,N,hn,_,_,j,hz,hc⟩ H
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨hp,hf⟩ := SmallWitness.refutes hz hc
  exact hf ((published_iff hp n).mpr (all_iff.mp H _ hp n hn))

theorem bounded_threshold : AllPentagons ↔ ∀ n : ℕ, 3 ≤ n → n ≤ 5 →
    ∀ K : ℕ, 0 < K → ∃ N : ℕ, K ≤ N ∧ hitsCount n N < (N/K)^4 := by
  rw [← not_iff_not,bounded_density]
  push Not
  constructor
  · rintro ⟨n,K,h₁,h₂,hk,h⟩
    exact ⟨n,h₁,h₂,K,hk,h⟩
  rintro ⟨n,h₁,h₂,K,hk,h⟩
  exact ⟨n,K,h₁,h₂,hk,h⟩

end PentMix.Table.Mesh
