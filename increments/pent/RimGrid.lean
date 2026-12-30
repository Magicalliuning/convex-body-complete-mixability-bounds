import RimFinite
import DyadicWitness

/-! A true failure survives the boundary-column screen at the exact parameters
of the bounded integer witness. All reconstructed sites use only arithmetic. -/
noncomputable section
open Set
namespace PentMix.Table.Rim
open Skip

variable {n m N : ℕ} {z : Par}

def passes (n : ℕ) (z : Par) :=
  (n = 3 ∧ Three (node z)) ∨ (n = 4 ∧ Four (node z)) ∨ (n = 5 ∧ Five (node z))

lemma screen (hz : z ∈ strict) (h : passes n z) : Published (body z) n := by
  have hv := (strict_info hz).1
  have hp := Skip.isPentagon hv
  have hc : ordered (body z) (node z) := (Shape.ccw hv).cycle
  rcases h with ⟨rfl,h₃⟩|⟨rfl,h₄⟩|⟨rfl,h₅⟩
  · exact three hp hc h₃
  · exact four hp hc h₄
  · exact five hp hc h₅

/-- It suffices that the excluded systems occupy all but a sparse set of grid points. -/
theorem of_sparse (hf : ∀ n : ℕ, 3 ≤ n → n ≤ 5 → Sparse {z | z ∈ strict ∧ ¬ passes n z}) :
    AllPentagons :=
  sparse_sufficient passes (fun _ _ _ _ hz => screen hz) hf

def filtered (n m : ℕ) (z : Par) : Prop :=
  z ∈ strict ∧ ¬ passes n z ∧ Mesh.SmallWitness z n m m

lemma filtered_iff (hn : 3 ≤ n) :
    filtered n m z ↔ z ∈ strict ∧ Mesh.SmallWitness z n m m := by
  let _ : NeZero n := ⟨by omega⟩
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · rintro ⟨hz,hw⟩
    exact ⟨hz,fun ht => (Mesh.SmallWitness.refutes hz hw).2 (screen hz ht),hw⟩

theorem filtered_failure : ¬ AllPentagons ↔
    ∃ n m : ℕ, 3 ≤ n ∧ n ≤ 5 ∧ ∃ j : Grid (4^m), filtered n m (site j) := by
  rw [Mesh.one_level]
  constructor
  · rintro ⟨n,m,hn,hm,j,h₀,hw⟩
    exact ⟨n,m,hn,hm,j,(filtered_iff hn).mpr ⟨h₀,hw⟩⟩
  · rintro ⟨n,m,hn,hm,j,hj⟩
    exact ⟨n,m,hn,hm,j,(filtered_iff hn).mp hj⟩

theorem filtered_density : ¬ AllPentagons ↔
    ∃ n K : ℕ, 3 ≤ n ∧ n ≤ 5 ∧ 0 < K ∧ ∀ N : ℕ, K ≤ N →
      (N/K)^4 ≤ count N {z | filtered n (Nat.log 4 N) z} := by
  have he (n N : ℕ) (hn : 3 ≤ n) :
      {z | filtered n (Nat.log 4 N) z} = Mesh.hits n N := by
    ext
    exact filtered_iff hn
  rw [Mesh.bounded_density]
  constructor
  · rintro ⟨n,K,hn,hm,hk,h⟩
    refine ⟨n,K,hn,hm,hk,fun N hN => ?_⟩
    rw [he n N hn]
    exact h N hN
  · rintro ⟨n,K,hn,hm,hk,h⟩
    refine ⟨n,K,hn,hm,hk,fun N hN => ?_⟩
    simpa only [Mesh.hitsCount,he n N hn] using h N hN

open OMA.S_finance_convex_body_complete_mixability in
theorem returns_to_problem (hn : 3 ≤ n) (hf : filtered n m z) :
    IsConvexBody (body z) ∧ ((body z).extremePoints ℝ).ncard = 5 ∧
      ¬ CompletelyMixable n (OMA.S_finance_convex_body_complete_mixability.uniformOn (body z)) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨hp,h⟩ := Mesh.SmallWitness.refutes hf.1 hf.2.2
  exact ⟨⟨hp.1,hp.2.1,hp.2.2.1⟩,hp.2.2.2,h⟩

end PentMix.Table.Rim
