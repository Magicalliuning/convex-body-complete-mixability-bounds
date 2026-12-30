import SkewFiveAC
import SkewFiveA2Mid
import SkewFiveA2Lo
import SkewFiveA2Half
import SkewFiveAX
import SkewFiveVStar
import SkewStrip
import SkewThreeWide

/-! Locate all possible failures for the two-parallel-pair family in two
disjoint open regions, with their counts fixed. -/
noncomputable section
open Set
namespace PentMix.Table.Param.SkewFiveAlmost
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open PentMix.Table.Param.SkewOut PentMix.Table.Param.SkewFive
open PentMix.Table.Param.SkewFiveAC PentMix.Table.Param.SkewFiveA2Lo
open PentMix.Table.Param.SkewFiveA2Mid PentMix.Table.Param.SkewFiveA2Half
open PentMix.Table.Param.SkewFiveAX PentMix.Table.Param.SkewFiveVStar
open PentMix.Table.Param.SkewStrip
open PentMix.Table.Param.SkewCutRange PentMix.Table.Param.SkewThreeWide
open Normalize

variable {u v : ℝ}

def Strip (u v : ℝ) : Prop :=
  6/25 < u ∧ u < 7/27 ∧ 0 < v ∧ v < 1/5 ∧ 49/25 < sx u v ∧ sx u v < 2

def Tip (u v : ℝ) : Prop :=
  1/2 < u ∧ u < 1 ∧ 0 < v ∧ v*(1+u) < u

theorem separate : ¬ (Strip u v ∧ Tip u v) := by
  rintro ⟨hs,ht⟩
  linarith only [hs.2.1,ht.1]

theorem ordered (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hvu : v ≤ u) (hn : ¬ Strip u v) : Published (Skew.beveled 1 u v) 5 := by
  rcases le_total (1/2) v with h | h
  · exact five_upper_square (h.trans hvu) hu.2 h hv.2
  rcases le_total (2+v) (sx u v) with hi | hi
  · exact five_ac hu.1 hu.2 hv.1 h hi
  rcases le_total v (6/25) with h₀ | h₀
  · rcases le_or_gt 2 (sx u v) with hlo | hlo
    · exact five_a2lo hu.1 hu.2 hv.1 h₀ hlo hi
    rcases le_or_gt u (6/25) with h₁ | h₁
    · exact five_lower_square hu.1 h₁ hv.1 h₀
    rcases le_or_gt (1/5) v with h₂ | h₂
    · have hu' := low_quarter hu hv h₂ hlo
      exact five_vstar (h₂.trans hvu) hu'.le h₂ (hvu.trans hu'.le)
    exact False.elim (hn ⟨h₁,low_cap hu hv hlo,hv.1,h₂,strip_floor hu hv h₁.le,hlo⟩)
  rcases le_total (1/4) u with h₁ | h₁
  · exact five_a2mid hu.1 hu.2 h₀ h (mid_floor hu ⟨h₀,h⟩ h₁ hvu).le hi
  exact five_vstar (by linarith) h₁ (by linarith) (hvu.trans h₁)

theorem three_off_tip (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hvu : v ≤ u) (ht : ¬ Tip u v) : Published (Skew.beveled 1 u v) 3 := by
  apply wide_three hu hv
  · rcases le_or_gt u (1/2) with h|h
    · exact .inl h
    exact .inr (le_of_not_gt fun he => ht ⟨h,hu.2,hv.1,he⟩)
  · exact .inr (by nlinarith only [hvu,mul_pos hu.1 hv.1])

theorem ordered_failure (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (hvu : v ≤ u) :
    (∃ n : ℕ, 3 ≤ n ∧ ¬ Published (Skew.beveled 1 u v) n) ↔
    (Tip u v ∧ ¬ Published (Skew.beveled 1 u v) 3) ∨
    (Strip u v ∧ ¬ Published (Skew.beveled 1 u v) 5) := by
  constructor
  · rintro ⟨n,hn,hf⟩
    by_cases h₃ : Published (Skew.beveled 1 u v) 3
    · have h₅ : ¬ Published (Skew.beveled 1 u v) 5 := fun h =>
        hf ((bevel_remaining_counts hu.1 hu.2 hv.1 hv.2).mpr ⟨h₃,h⟩ n hn)
      exact .inr ⟨Classical.byContradiction fun h => h₅ (ordered hu hv hvu h),h₅⟩
    exact .inl ⟨Classical.byContradiction fun h => h₃ (three_off_tip hu hv hvu h),h₃⟩
  rintro (⟨_,h⟩|⟨_,h⟩)
  · exact ⟨3,le_rfl,h⟩
  · exact ⟨5,by decide,h⟩

theorem away (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hvu : v ≤ u) (hs : ¬ Strip u v) (ht : ¬ Tip u v) :
    ∀ n : ℕ, 3 ≤ n → Published (Skew.beveled 1 u v) n :=
  (bevel_remaining_counts hu.1 hu.2 hv.1 hv.2).mpr
    ⟨three_off_tip hu hv hvu ht,ordered hu hv hvu hs⟩

theorem lower_all (hu : u ∈ Ioc (0:ℝ) (6/25)) (hv : v ∈ Ioc (0:ℝ) (6/25)) :
    ∀ n : ℕ, 3 ≤ n → Published (Skew.beveled 1 u v) n := by
  have h1 : u < 1 := by linarith [hu.2]
  have h2 : v < 1 := by linarith [hv.2]
  exact (bevel_remaining_counts hu.1 h1 hv.1 h2).mpr
    ⟨wide_three ⟨hu.1,h1⟩ ⟨hv.1,h2⟩ (.inl (by linarith [hu.2]))
      (.inl (by linarith [hv.2])),five_lower_square hu.1 hu.2 hv.1 hv.2⟩

theorem upper_all (hu : u ∈ Ico (1/2:ℝ) 1) (hv : v ∈ Ico (1/2:ℝ) 1) :
    ∀ n : ℕ, 3 ≤ n → Published (Skew.beveled 1 u v) n := by
  have h1 : 0 < u := by linarith [hu.1]
  have h2 : 0 < v := by linarith [hv.1]
  exact (bevel_remaining_counts h1 hu.2 h2 hv.2).mpr
    ⟨wide_three ⟨h1,hu.2⟩ ⟨h2,hv.2⟩
      (.inr (by nlinarith [hu.2,mul_le_mul_of_nonneg_right hv.1 h1.le,hv.1]))
      (.inr (by nlinarith [hv.2,mul_le_mul_of_nonneg_right hu.1 h2.le,hu.1])),
      five_upper_square hu.1 hu.2 hv.1 hv.2⟩

end PentMix.Table.Param.SkewFiveAlmost
