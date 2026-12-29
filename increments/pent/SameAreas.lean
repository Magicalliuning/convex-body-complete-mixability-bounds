import CutSquare

/- An equality-of-data test. The pentagon, centroid, contacts, weights
and first reflection are fixed. Only the second prefix changes. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.LocalAreas.Example
open Normalize Pair

def X := xy (1/4) 1
def Y' := xy (1/2) (1/2)
def Z := xy 1 (1/4)

lemma sums : triple P a a a = X ∧ triple P a a b = Y' ∧ triple P b b c = Z := by
  refine ⟨?_,?_,?_⟩
  all_goals
    rw [triple,meanP,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [X,Y',Z,a,b,c,xy,PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply]

lemma choices : Available P A X ∧ Available P A Y' ∧ Available P A Z := by
  have ha : a ∈ A := by simp [A]
  have hb : b ∈ A := by simp [A]
  have hc : c ∈ A := by simp [A]
  rw [← sums.1,← sums.2.1,← sums.2.2]
  exact ⟨avail P ha ha ha,avail P ha ha hb,avail P hb hb hc⟩

lemma domains : lens P X = box (1/4) 1 ∧ lens P Y' = box (1/2) (1/2) ∧
    lens P Z = box 1 (1/4) :=
  ⟨rectangle _ _ (by norm_num) (by norm_num) (by norm_num),
   rectangle _ _ (by norm_num) (by norm_num) (by norm_num),
   rectangle _ _ (by norm_num) (by norm_num) (by norm_num)⟩

lemma same : volume.real (lens P X) = 1/4 ∧ volume.real (lens P Y') = 1/4 ∧
    volume.real (lens P Z) = 1/4 := by
  rw [domains.1,domains.2.1,domains.2.2,box_area (by norm_num) (by norm_num),
    box_area (by norm_num) (by norm_num),box_area (by norm_num) (by norm_num)]
  norm_num

lemma common : shared P X Y' = box (1/4) (1/2) ∧ shared P X Z = box (1/4) (1/4) := by
  unfold shared
  rw [domains.1,domains.2.1,domains.2.2,box_meet,box_meet]
  norm_num [min_def]

lemma recovered_zero : volume.real (lens (shared P X Y') Y') = 0 ∧
    volume.real (lens (shared P X Z) Z) = 0 := by
  rw [common.1,common.2]
  constructor
  · have hv : volume (lens (box (1/4) (1/2)) Y') = 0 := by
      apply measure_mono_null _ (ae_iff.mp (ae_coord_ne X))
      intro p hp hn
      have hx : p 0 ≤ 1/4 := hp.1.1.2
      have hy : (1/2:ℝ) - p 0 ≤ 1/4 := hp.2.1.2
      apply hn
      change (1/4:ℝ)-p 0 = 0
      linarith
    rw [measureReal_def,hv,ENNReal.toReal_zero]
  have he : lens (box (1/4) (1/4)) Z = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    have hx : p 0 ≤ 1/4 := hp.1.1.2
    have hy : (1:ℝ)-p 0 ≤ 1/4 := hp.2.1.2
    linarith
  rw [he,measureReal_empty]

theorem different : paired P X Y' = 1/4 ∧ paired P X Z = 3/8 := by
  unfold paired
  rw [same.1,same.2.1,same.2.2,recovered_zero.1,recovered_zero.2,common.1,common.2,
    box_area (by norm_num) (by norm_num),box_area (by norm_num) (by norm_num)]
  norm_num

theorem different_sides : 5*paired P X Y' < 2*volume.real P ∧ 2*volume.real P < 5*paired P X Z := by
  rw [different.1,different.2,massP]
  norm_num

theorem no_local_rule :
    ¬ ∃ test : ℝ → ℝ → Prop, ∀ s t, Available P A s → Available P A t →
      (test (volume.real (lens P s)) (volume.real (lens P t)) ↔
        2*volume.real P ≤ 5*paired P s t) := by
  rintro ⟨test,h⟩
  have a := (h X Z choices.1 choices.2.2).mpr different_sides.2.le
  rw [same.2.2,← same.2.1] at a
  exact different_sides.1.not_ge ((h X Y' choices.1 choices.2.1).mp a)

theorem coverage_test :
    IsPentagon P ∧ Contacts P A ∧ Aligned P a b c (8/63) (21/63) (34/63) ∧
    Available P A X ∧ Available P A Y' ∧ Available P A Z ∧
    volume.real (lens P X) = 1/4 ∧ volume.real (lens P Y') = 1/4 ∧
    volume.real (lens P Z) = 1/4 ∧
    volume.real P - volume.real (residue P [X,Y']) = 1/4 ∧
    volume.real P - volume.real (residue P [X,Z]) = 3/8 ∧
    5*paired P X Y' < 2*volume.real P ∧ 2*volume.real P < 5*paired P X Z := by
  rw [pair_formula pent,pair_formula pent]
  exact ⟨pent,contacts,aligned,choices.1,choices.2.1,choices.2.2,same.1,same.2.1,same.2.2,
    different.1,different.2,different_sides⟩

end PentMix.Table.LocalAreas.Example
