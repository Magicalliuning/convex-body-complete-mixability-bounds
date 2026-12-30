import BucketSizes
import RimGrid

/-! A single natural search index. The finite verification never needs a loop
over all triples, quadruples or quintuples of triangle labels. -/
noncomputable section
open Set
namespace PentMix.Table.Mesh
open Skip

variable {n m B : ℕ} {z : Par}

/-- The operational certificate only uses site labels and the two finite
domains of pair sums. The weights need not be chosen minimally. -/
def ShortCost (z : Par) (n m B : ℕ) :=
  ∃ w : Label m → ℤ, (∀ i, |w i| ≤ (B:ℤ)) ∧ total z (fun i => (w i:ℝ)) < 0 ∧
    Tables (bin z m) w B n (nearBin z n m)

theorem short_iff (hn : 3 ≤ n) (hn' : n ≤ 5) :
    ShortCost z n m B ↔ rounded z n m B := by
  constructor
  · rintro ⟨w,hb,hw,ht⟩
    exact ⟨w,hb,hw,ht.full⟩
  rintro ⟨w,hb,hw,ht⟩
  exact ⟨w,hb,hw,Full.tables hn hn' hb ht⟩

theorem SmallWitness.compress (h : SmallWitness z n m B) (hn : 3 ≤ n) (hn' : n ≤ 5) :
    ShortCost z n m B := (short_iff hn hn').mpr h.round

theorem ShortCost.refutes (hz : z ∈ strict) (h : ShortCost z n m B) (hn : 3 ≤ n) (hn' : n ≤ 5) :
    IsPentagon (body z) ∧ ¬ Published (body z) n := by
  let _ : NeZero n := ⟨by omega⟩
  exact ((short_iff hn hn').mp h).refutes hz

theorem ShortCost.retained (hz : z ∈ strict) (h : ShortCost z n m B)
    (hn : 3 ≤ n) (hn' : n ≤ 5) : ¬ Rim.passes n z :=
  fun ht => (h.refutes hz hn hn').2 (Rim.screen hz ht)

theorem fixed_failure (hz : z ∈ strict) (hn : 3 ≤ n) (hn' : n ≤ 5) :
    ¬ Published (body z) n ↔
      ∃ B M : ℕ, ∀ m : ℕ, M ≤ m → ShortCost z n m B := by
  constructor
  · intro hf
    let _ : NeZero n := ⟨by omega⟩
    have hv := (strict_info hz).1
    have hp := isPentagon hv
    have hs : z ∈ bad n := ⟨hz,fun h => hf ((published_iff hp n).mpr ((mix_iff hv).mpr h))⟩
    obtain ⟨f,hf'⟩ := common_test hs
    obtain ⟨_,_,hU,_,B,M,hM⟩ := height_patch hf'
    exact ⟨B,M,fun m hm => (hM m hm _ hU).compress hn hn'⟩
  rintro ⟨_,M,hM⟩
  exact ((hM M le_rfl).refutes hz hn hn').2

def shortAt (n m : ℕ) :=
  ∃ j : Grid (4^m), site j ∈ strict ∧ ShortCost (site j) n m m

theorem short_level : ¬ AllPentagons ↔ ∃ n m, 3 ≤ n ∧ n ≤ 5 ∧ shortAt n m := by
  constructor
  · intro h
    obtain ⟨n,m,hn,hn',j,hz,hw⟩ := one_level.mp h
    exact ⟨n,m,hn,hn',j,hz,hw.compress hn hn'⟩
  rintro ⟨n,_,hn,hn',j,hz,hw⟩ H
  obtain ⟨hp,hf⟩ := hw.refutes hz hn hn'
  exact hf (H _ n ⟨hp.1,hp.2.1,hp.2.2.1⟩ hp.2.2.2 hn)

theorem short_eventually : ¬ AllPentagons ↔
    ∃ n K : ℕ, 3 ≤ n ∧ n ≤ 5 ∧ ∀ m : ℕ, K ≤ m → shortAt n m := by
  constructor
  · intro h
    obtain ⟨n,K,hn,hn',hw⟩ := persistent_failure.mp h
    refine ⟨n,K,hn,hn',fun m hm => ?_⟩
    obtain ⟨j,hz,hc⟩ := hw m hm
    exact ⟨j,hz,hc.compress hn hn'⟩
  rintro ⟨n,K,hn,hn',h⟩
  exact short_level.mpr ⟨n,K,hn,hn',h K le_rfl⟩

def shortHits (n N : ℕ) : Set Par :=
  {z | z ∈ strict ∧ ShortCost z n (Nat.log 4 N) (Nat.log 4 N)}

theorem short_density : ¬ AllPentagons ↔
    ∃ n K : ℕ, 3 ≤ n ∧ n ≤ 5 ∧ 0 < K ∧ ∀ N : ℕ, K ≤ N →
      (N/K)^4 ≤ count N (shortHits n N) := by
  constructor
  · intro h
    obtain ⟨n,K,hn,hn',hk,hg⟩ := bounded_density.mp h
    refine ⟨n,K,hn,hn',hk,fun N hN => (hg N hN).trans (count_mono ?_ N)⟩
    intro s hs
    exact ⟨hs.1,hs.2.compress hn hn'⟩
  rintro ⟨n,K,hn,hn',hk,hg⟩ H
  have h₀ : 0 < count K (shortHits n K) :=
    (pow_pos (Nat.div_pos le_rfl hk) 4).trans_le (hg K le_rfl)
  obtain ⟨z,hz,hw⟩ := count_zero h₀
  obtain ⟨hp,hf⟩ := hw.refutes hz hn hn'
  exact hf (H _ n ⟨hp.1,hp.2.1,hp.2.2.1⟩ hp.2.2.2 hn)

open OMA.S_finance_convex_body_complete_mixability in
theorem original_refutation (hz : z ∈ strict) (h : ShortCost z n m B)
    (hn : 3 ≤ n) (hn' : n ≤ 5) :
    IsConvexBody (body z) ∧ ((body z).extremePoints ℝ).ncard = 5 ∧
      ¬ CompletelyMixable n (OMA.S_finance_convex_body_complete_mixability.uniformOn (body z)) := by
  obtain ⟨hp,hf⟩ := h.refutes hz hn hn'
  exact ⟨⟨hp.1,hp.2.1,hp.2.2.1⟩,hp.2.2.2,hf⟩

end PentMix.Table.Mesh
