import BevelAll
import TrimMask

/- Intrinsic version with no scale or coordinate hypothesis on K.
In counterclockwise order AB is parallel to DE, AE to BC, and BE to
the cut CD. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param
open Normalize
variable {P : Set E} {a b c d e : E}

def ParallelCuts (a b c d e : E) : Prop :=
  det 0 (b-a) (d-e) = 0 ∧ det 0 (e-a) (c-b) = 0 ∧ det 0 (e-b) (d-c) = 0

lemma direct (h : Cycle P a b c d e) (hs : ParallelCuts a b c d e) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ c = a+(b-a)+p • (e-a) ∧ d = a+p • (b-a)+(e-a) := by
  obtain ⟨hl,hr,ht⟩ := hs
  simp only [det,PiLp.zero_apply,PiLp.sub_apply] at hl hr ht
  have hc : det a c e = det a b e := by unfold det;linarith only [hr]
  have hd : det a b d = det a b e := by unfold det;linarith only [hl]
  have hs' : det a b c = det a d e := by unfold det;linarith only [hl,hr,ht]
  let p := det a b c / det a b e
  have hpos : 0 < p := div_pos h.abc h.abe
  have h₁ : c = a+(b-a)+p • (e-a) := by
    have hx := Skip.basis_identity h.abe.ne' c
    rw [hc,div_self h.abe.ne',frame_xy,one_smul] at hx
    exact hx.symm
  have h₂ : d = a+p • (b-a)+(e-a) := by
    have hx := Skip.basis_identity h.abe.ne' d
    rw [hd,div_self h.abe.ne',← hs',frame_xy,one_smul] at hx
    exact hx.symm
  have he : det b c d = (p*det a b e)*(1-p) := by
    rw [h₁,h₂]
    simp only [det,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    ring
  have hb := h.bcd
  rw [he] at hb
  exact ⟨p,hpos,sub_pos.mp (pos_of_mul_pos_right hb (mul_pos hpos h.abe).le),h₁,h₂⟩

theorem parallel_all (hp : IsPentagon P) (h : Cycle P a b c d e)
    (hs : ParallelCuts a b c d e) (n : ℕ) (hn : 3 ≤ n) : Published P n := by
  obtain ⟨p,hp₀,hp₁,hc,hd⟩ := direct h hs
  have hr : det 0 (b-a) (e-a) ≠ 0 := by rw [Slide.chart_det];exact h.abe.ne'
  have he := (bevel_images hp₀ hp₁ a (b-a) (e-a) hr).2 n hn
  rw [← hc,← hd,show a+(b-a)=b by abel,show a+(e-a)=e by abel,hull5,← h.vertices,hp.hull] at he
  exact he

def BeyondBevels (P : Set E) : Prop :=
  ∀ a b c d e, Cycle P a b c d e → ¬ ParallelCuts a b c d e

theorem after_bevels :
    AllPentagons ↔ ∀ P, IsPentagon P → BeyondBevels P →
      ∀ k ∈ Icc (1:ℕ) 3, LocalAreas.Residue P k → Published P (k+2) := by
  rw [LocalAreas.all_iff_residue]
  constructor
  · exact fun h P hp _ => h P hp
  intro h P hp k hk ht
  by_cases hb : BeyondBevels P
  · exact h P hp hb k hk ht
  unfold BeyondBevels at hb
  push Not at hb
  obtain ⟨a,b,c,d,e,hc,hs⟩ := hb
  exact parallel_all hp hc hs _ (by have := hk.1;omega)

theorem trimmed_all :
    IsPentagon Trim.K ∧ (∀ n, 3 ≤ n → Published Trim.K n) ∧ ¬ LocalAreas.Good Trim.K 2 := by
  refine ⟨Trim.pent,?_,Trim.not_good_four⟩
  exact parallel_all Trim.pent Trim.ordered.cycle (by
    norm_num [ParallelCuts,det,Trim.a,Trim.b,Trim.c,Trim.d,Trim.e,Trim.V,PiLp.sub_apply])

end PentMix.Table.Param
