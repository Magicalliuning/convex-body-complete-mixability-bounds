import CornerAll

/-! Close the entire two-parallel-pair family. The residual problem
involves other convex pentagons at the same three short counts. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Param.Corner
open Normalize Skew SkewOut CornerAll

theorem unit_all {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (n : ℕ) (hn : 3 ≤ n) : Published (beveled 1 u v) n := by
  have hk := bevel_size hu.1 hu.2 hv.1 hv.2
  have hs : Pairs O (B 1) (C 1 u) (D 1 v) (E₀ 1) := by
    constructor <;> simp [det,O,B,C,D,E₀,xy]
  exact paired hk.pent hk.order.cycle hs n hn

theorem affine_all {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (o r s : E) (hd : det 0 r s ≠ 0) (n : ℕ) (hn : 3 ≤ n) :
    Published (hull5 o (o+r) (o+r+u • s) (o+v • r+s) (o+s)) n := by
  have h := push (unit_all hu hv n hn) hd o
  unfold beveled O B C D E₀ at h
  rw [frame_hull5] at h
  simp only [frame_xy,zero_smul,one_smul,add_zero] at h
  exact h

def ParallelPairs (P : Set E) : Prop :=
  ∃ a b c d e, Cycle P a b c d e ∧ det 0 (b-a) (d-e) = 0 ∧ det 0 (e-a) (c-b) = 0

open OMA.S_finance_convex_body_complete_mixability in
theorem original (K : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ)
    (hb : IsConvexBody K) (he : (K.extremePoints ℝ).ncard = 5)
    (h : ParallelPairs K) (hn : 3 ≤ n) :
    CompletelyMixable n (OMA.S_finance_convex_body_complete_mixability.uniformOn K) := by
  obtain ⟨a,b,c,d,e,hc,hs⟩ := h
  exact paired ⟨hb.1,hb.2.1,hb.2.2,he⟩ hc hs n hn

theorem leftover :
    AllPentagons ↔ ∀ P, IsPentagon P → ¬ ParallelPairs P →
      Published P 3 ∧ Published P 4 ∧ Published P 5 := by
  rw [three_counts]
  constructor
  · intro h P hp _
    simp_rw [published_iff hp]
    exact h P hp
  intro h P hp
  by_cases h₀ : ParallelPairs P
  · have hg (n : ℕ) (hn : 3 ≤ n) : Mix P n :=
      (published_iff hp n).mp (original P n ⟨hp.1,hp.2.1,hp.2.2.1⟩ hp.2.2.2 h₀ hn)
    exact ⟨hg 3 le_rfl,hg 4 (by decide),hg 5 (by decide)⟩
  simpa only [published_iff hp] using h P hp h₀

end PentMix.Table.Param.Corner
