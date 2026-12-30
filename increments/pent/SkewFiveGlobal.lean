import SkewFiveAlmost
import SkewFiveSliver

/-! Five copies for a pentagon with two parallel pairs. -/
noncomputable section
open Set
namespace PentMix.Table.Param.SkewFiveGlobal
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open PentMix.Table.Param.SkewOut PentMix.Table.Param.SkewFive
open PentMix.Table.Param.SkewFiveAC PentMix.Table.Param.SkewFiveA2Lo
open PentMix.Table.Param.SkewFiveA2Mid PentMix.Table.Param.SkewFiveA2Half
open PentMix.Table.Param.SkewFiveAX PentMix.Table.Param.SkewFiveVStar
open PentMix.Table.Param.SkewFiveSliver PentMix.Table.Param.SkewStrip
open PentMix.Table.Param.SkewCutRange PentMix.Table.Param.SkewThreeWide
open Normalize

variable {u v : ℝ} {P : Set E} {a b c d e : E}

theorem ordered (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hvu : v ≤ u) : Published (Skew.beveled 1 u v) 5 := by
  by_cases hs : SkewFiveAlmost.Strip u v
  · obtain ⟨_,_,hv₁,hv₂,hlo,hhi⟩ := hs
    exact five_sliver hu ⟨hv₁,hv₂⟩ ⟨hlo,hhi⟩
  exact SkewFiveAlmost.ordered hu hv hvu hs

theorem all_five (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    Published (Skew.beveled 1 u v) 5 := by
  rcases le_total v u with h | h
  · exact ordered hu hv h
  exact exchange_n (ordered hv hu h)

theorem affine_five (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (o r s : E) (hd : det 0 r s ≠ 0) :
    Published (hull5 o (o+r) (o+r+u • s) (o+v • r+s) (o+s)) 5 := by
  have h := push (all_five hu hv) hd o
  unfold Skew.beveled O B C D E₀ at h
  rw [frame_hull5] at h
  simp only [frame_xy,zero_smul,one_smul,add_zero] at h
  exact h

theorem parallel_five (hp : IsPentagon P) (h : Cycle P a b c d e)
    (hs : Skew.Pairs a b c d e) :
    OMA.S_finance_convex_body_complete_mixability.CompletelyMixable 5
      (OMA.S_finance_convex_body_complete_mixability.uniformOn P) := by
  obtain ⟨p,hp₀,q,hq₀,hc,hd⟩ := Skew.recover h hs
  have hr : det 0 (b-a) (e-a) ≠ 0 := by rw [Slide.chart_det]; exact h.abe.ne'
  have he := affine_five hp₀ hq₀ a (b-a) (e-a) hr
  rw [← hc,← hd,show a+(b-a)=b by abel,show a+(e-a)=e by abel,hull5,← h.vertices,hp.hull] at he
  exact he

theorem parallel_iff_three (hp : IsPentagon P) (h : Cycle P a b c d e)
    (hs : Skew.Pairs a b c d e) :
    (∀ n : ℕ, 3 ≤ n → Published P n) ↔ Published P 3 := by
  rw [Skew.remaining_counts hp h hs]
  exact and_iff_left (parallel_five hp h hs)

theorem all_wide (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (h₁ : u ≤ 1/2 ∨ u ≤ v*(1+u)) (h₂ : v ≤ 1/2 ∨ v ≤ u*(1+v)) :
    ∀ n : ℕ, 3 ≤ n → Published (Skew.beveled 1 u v) n :=
  (bevel_remaining_counts hu.1 hu.2 hv.1 hv.2).mpr ⟨wide_three hu hv h₁ h₂,all_five hu hv⟩

theorem parallel_all_wide (hp : IsPentagon P) (h : Cycle P a b c d e)
    (hs : Skew.Pairs a b c d e)
    (h₁ : 2 * det a b c ≤ det a b e ∨
      det a b c * det a b e ≤ det a d e * (det a b e + det a b c))
    (h₂ : 2 * det a d e ≤ det a b e ∨
      det a d e * det a b e ≤ det a b c * (det a b e + det a d e)) :
    ∀ n : ℕ, 3 ≤ n → Published P n :=
  (parallel_iff_three hp h hs).mpr (parallel_three_wide hp h hs h₁ h₂)

def Corner : Prop :=
  ∀ u v : ℝ, 1/2 < u → u < 1 → 0 < v → v*(1+u) < u →
    Published (Skew.beveled 1 u v) 3

theorem corner_iff :
    (∀ P : Set E, IsPentagon P → ∀ a b c d e, Cycle P a b c d e →
      Skew.Pairs a b c d e → ∀ n : ℕ, 3 ≤ n → Published P n) ↔ Corner := by
  constructor
  · intro H u v hu hu1 hv hlo
    have hu' : 0 < u := by linarith
    have hv1 : v < 1 := by nlinarith [mul_pos hu' hv]
    have h := bevel_size hu' hu1 hv hv1
    have hs : Skew.Pairs O (B 1) (C 1 u) (D 1 v) (E₀ 1) := by
      constructor <;> simp [det,O,B,C,D,E₀,xy]
    exact H _ h.pent _ _ _ _ _ h.order.cycle hs 3 le_rfl
  · intro H K hp a b c d e h hs
    apply (parallel_iff_three hp h hs).mpr
    obtain ⟨p,hp₀,q,hq₀,hc,hd⟩ := Skew.recover h hs
    have ht : Published (Skew.beveled 1 p q) 3 := by
      by_cases h₁ : p ≤ 1/2 ∨ p ≤ q*(1+p)
      · by_cases h₂ : q ≤ 1/2 ∨ q ≤ p*(1+q)
        · exact wide_three hp₀ hq₀ h₁ h₂
        push Not at h₂
        exact exchange_n (H q p h₂.1 hq₀.2 hp₀.1 h₂.2)
      push Not at h₁
      exact H p q h₁.1 hp₀.2 hq₀.1 h₁.2
    have hr : det 0 (b-a) (e-a) ≠ 0 := by rw [Slide.chart_det]; exact h.abe.ne'
    have he := push ht hr a
    unfold Skew.beveled O B C D E₀ at he
    rw [frame_hull5] at he
    simp only [frame_xy,zero_smul,one_smul,add_zero] at he
    rw [← hc,← hd,show a+(b-a)=b by abel,show a+(e-a)=e by abel,hull5,← h.vertices,hp.hull] at he
    exact he

end PentMix.Table.Param.SkewFiveGlobal
