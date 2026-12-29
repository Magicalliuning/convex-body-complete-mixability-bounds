import MeshBounded
noncomputable section
namespace PentMix.Table.Mesh
open Skip

/-- The only unbounded search index is m. The denominator is 4^m.
The words and coefficients in the test are both bounded in terms of m. -/
def atLevel (n m : ℕ) :=
  ∃ j : Grid (4^m), site j ∈ strict ∧ SmallWitness (site j) n m m

lemma level_refutes {m n : ℕ} (h : atLevel n m) (hn : 3 ≤ n) : ¬ AllPentagons := by
  obtain ⟨j,hz,hc⟩ := h
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨hp,hf⟩ := SmallWitness.refutes hz hc
  exact fun H => hf ((published_iff hp n).mpr (all_iff.mp H _ hp n hn))

theorem persistent_failure :
    ¬ AllPentagons ↔ ∃ n m₀ : ℕ, 3 ≤ n ∧ n ≤ 5 ∧ ∀ m : ℕ, m₀ ≤ m → atLevel n m := by
  constructor
  · intro h
    obtain ⟨n,K,hn,hm,hk,hg⟩ := bounded_density.mp h
    refine ⟨n,K,hn,hm,?_⟩
    intro m hM
    have hN : K ≤ 4^m := hM.trans (Nat.lt_pow_self (by decide : 1<4)).le
    have h₀ : 0 < count (4^m) (hits n (4^m)) :=
      (pow_pos (Nat.div_pos hN hk) 4).trans_le (hg _ hN)
    classical
    obtain ⟨j,hj⟩ := Finset.card_pos.mp h₀
    obtain ⟨hs,hw⟩ := (Finset.mem_filter.mp hj).2
    rw [Nat.log_pow (by decide : 1<4)] at hw
    exact ⟨j,hs,hw⟩
  rintro ⟨n,m,hn,_,h⟩
  exact level_refutes (h m le_rfl) hn

theorem one_level : ¬ AllPentagons ↔ ∃ n m : ℕ, 3 ≤ n ∧ n ≤ 5 ∧ atLevel n m := by
  constructor
  · intro h
    obtain ⟨n,m,hn,hm,hg⟩ := persistent_failure.mp h
    exact ⟨n,m,hn,hm,hg m le_rfl⟩
  rintro ⟨n,m,hn,_,h⟩
  exact level_refutes h hn

end PentMix.Table.Mesh
