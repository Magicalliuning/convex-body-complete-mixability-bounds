import PentagonBase

/- Definitions by @nlhoahiep, Apache-2.0. Adapted by retaining only
the definitions and narrowing imports. Source lefttosolve2/open-math-agents, main,
statements/finance-convex-body-complete-mixability.lean,
Git blob fb61d0ccf836f8178ab660908eee1d3d68f49f6c. -/
namespace OMA.S_finance_convex_body_complete_mixability

open MeasureTheory

/-- The uniform probability measure on `K`. -/
noncomputable def uniformOn {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume K)⁻¹ • volume.restrict K

/-- `K` is a convex body: compact, convex, with nonempty interior. -/
def IsConvexBody {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- `ν` is `n`-completely mixable: some coupling of `n` copies of `ν` has an a.s. constant sum. -/
def CompletelyMixable {d : ℕ} (n : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ μ : Measure (Fin n → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ ∧
    (∀ i, μ.map (fun x => x i) = ν) ∧
    ∃ s : EuclideanSpace ℝ (Fin d), ∀ᵐ x ∂μ, ∑ i, x i = s

end OMA.S_finance_convex_body_complete_mixability

namespace PentMix
open OMA.S_finance_convex_body_complete_mixability
abbrev Published (P : Set E) (n : ℕ) :=
  CompletelyMixable n (OMA.S_finance_convex_body_complete_mixability.uniformOn P)

theorem published_iff {P : Set E} (hp : IsPentagon P) (n : ℕ) :
    Published P n ↔ Mix P n := by
  constructor
  · rintro ⟨μ,hm,hf,s,hs⟩
    have h : Joint P n s := ⟨μ,hm,hf,hs⟩
    rw [Mix,← h.sum_eq_centroid hp]
    exact h
  · rintro ⟨μ,hm,hf,hs⟩
    exact ⟨μ,hm,hf,_,hs⟩

def AllPentagons : Prop :=
  ∀ (K : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ), IsConvexBody K →
    (K.extremePoints ℝ).ncard = 5 → 2 + 1 ≤ n →
    CompletelyMixable n (OMA.S_finance_convex_body_complete_mixability.uniformOn K)

theorem all_iff : AllPentagons ↔ Claim := by
  constructor
  · exact fun h P hp n hn => (published_iff hp n).mp
      (h P n ⟨hp.1,hp.2.1,hp.2.2.1⟩ hp.2.2.2 hn)
  · intro h P n hb he hn
    have hp : IsPentagon P := ⟨hb.1,hb.2.1,hb.2.2,he⟩
    exact (published_iff hp n).mpr (h P hp n hn)

theorem three_counts :
    AllPentagons ↔ ∀ P, IsPentagon P → Mix P 3 ∧ Mix P 4 ∧ Mix P 5 :=
  all_iff.trans claim_iff

theorem bad_count (P : Set E) (hp : IsPentagon P) :
    (∃ n, 3 ≤ n ∧ ¬ Published P n) ↔
    ∃ n, 3 ≤ n ∧ n ≤ 5 ∧ ¬ Mix P n := by
  simp_rw [published_iff hp]
  constructor
  · rintro ⟨n,hn,h⟩
    by_contra! hm
    exact h ((mix_all_iff P).mpr ⟨hm 3 (by decide) (by decide),
      hm 4 (by decide) (by decide),hm 5 (by decide) (by decide)⟩ n hn)
  · rintro ⟨n,hn,_,h⟩
    exact ⟨n,hn,h⟩

end PentMix
