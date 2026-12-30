import SignWords
import TripleChart

/-! Three fixed balanced columns in each chamber. All sites use only the
four scalar parameters. No further choices of boundary intersections
or auxiliary columns are required to state the tests. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Signs
open Normalize Diagonal

variable {P : Set E} {u v p q : ℝ}

def word (u v p q : ℝ) (x y : E) : Fin 3 → E :=
  ![x,y,target u v p q - x - y]

abbrev ThreeWords := Fin 3 → Fin 3 → E

def X (u v p q : ℝ) : ThreeWords :=
  ![word u v p q (xy u (-p)) (xy 0 1),
    word u v p q (xy 1 0) (xy (-q) v),
    ![xy 0 0,rightPoint u v p q,leftPoint u v p q]]

def Y (u v p q : ℝ) : ThreeWords :=
  ![word u v p q (xy 0 0) (xy 1 0),
    word u v p q (xy 0 1) (xy 0 0),
    word u v p q (xy (-q) v) (xy u (-p))]

def locX : Fin 5 → Index 3 := ![(2,0),(0,0),(1,0),(0,1),(1,1)]
def locY : Fin 5 → Index 3 := ![(0,0),(2,1),(0,1),(1,0),(2,0)]

lemma Strict.signs (h : Strict u v p q) :
    (safe (xy 0 0) (xy u (-p)) (xy 1 0) (xy 0 1) (xy (-q) v) ↔ 0 < left u v p q) ∧
    (safe (xy 0 1) (xy (-q) v) (xy 0 0) (xy u (-p)) (xy 1 0) ↔ 0 < right u v p q) ∧
    (safe (xy (-q) v) (xy 0 0) (xy u (-p)) (xy 1 0) (xy 0 1) ↔ 0 < middle u v p q) := by
  exact tests h.cycle (T:=1) (by constructor <;> simp [Skip.dxy])

lemma three_slots {a b c : E} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (ht : a + b + c = (3:ℕ) • centroid P) :
    ![a,b,c] ∈ Dual.slice 3 P (3 • centroid P) := by
  refine ⟨fun i => ?_,?_⟩
  · fin_cases i <;> assumption
  · rw [Fin.sum_univ_three];exact ht

lemma word_ok (h : Strict u v p q) {o a b c d : E} (hc : Cycle (Skip.core u v p q) o a b c d)
    (hs : safe o a b c d) :
    word u v p q o b ∈ Dual.slice 3 (Skip.core u v p q) (3 • centroid (Skip.core u v p q)) := by
  rw [word,← h.sum]
  exact three_slots hc.mem hc.next.next.mem (interior_subset (inside h.pent hc hs))
    (third_eq _ _ _)

lemma cover_X (h : Domain u v p q) (ha : left u v p q ≤ 0) :
    Cover (Skip.core u v p q) (Skip.model u v p q) (X u v p q) locX := by
  have hc := h.toStrict.cycle
  obtain ⟨h₁,h₂,_⟩ := h.toStrict.signs
  have he := mt h₁.mp (not_lt.mpr ha)
  have hf := mt h₂.mp (not_lt.mpr ((h.toStrict.comp h.dir).trans ha))
  have hg := ((three_choices hc).resolve_left he).resolve_right hf
  have hh := ((three_choices hc.next.next.next).resolve_left hf).resolve_left he
  refine ⟨?_,?_⟩
  · intro i;fin_cases i <;> rfl
  intro i
  fin_cases i
  · exact word_ok h.toStrict hc.next hh
  · exact word_ok h.toStrict hc.next.next hg
  · obtain ⟨hr,hl⟩ := fractions h ha
    have hv := h.toStrict.pent.2.1
    exact three_slots hc.mem (blend_mem hv hc.next.mem hc.next.next.mem hr)
      (blend_mem hv hc.next.next.next.next.mem hc.next.next.next.mem hl) (third_word_sum h ha)

lemma cover_Y (h : Domain u v p q) (hr : 0 < right u v p q) (hm : 0 < middle u v p q) :
    Cover (Skip.core u v p q) (Skip.model u v p q) (Y u v p q) locY := by
  have hc := h.toStrict.cycle
  obtain ⟨h₁,h₂,h₃⟩ := h.toStrict.signs
  refine ⟨?_,?_⟩
  · intro i;fin_cases i <;> rfl
  intro i
  fin_cases i
  · exact word_ok h.toStrict hc (h₁.mpr (hr.trans_le (h.toStrict.comp h.dir)))
  · exact word_ok h.toStrict hc.next.next.next (h₂.mpr hr)
  · exact word_ok h.toStrict hc.next.next.next.next (h₃.mpr hm)

def Check (u v p q : ℝ) : Prop :=
  if left u v p q ≤ 0 then Pass (Skip.model u v p q) (X u v p q) locX
  else Pass (Skip.model u v p q) (Y u v p q) locY

theorem three (h : Domain u v p q) (ht : Check u v p q) : Published (Skip.core u v p q) 3 := by
  have ho : Rim.ordered (Skip.core u v p q) (Skip.model u v p q) := h.toStrict.cycle
  unfold Check at ht
  split at ht
  · next ha => exact (cover_X h ha).published h.toStrict.pent ho ht
  · next ha =>
    obtain ⟨hr,hm⟩ := h.shape.resolve_left ha
    exact (cover_Y h hr hm).published h.toStrict.pent ho ht

theorem solve_three (H : ∀ u v p q, Domain u v p q → Check u v p q) :
    ∀ P, IsPentagon P → Published P 3 :=
  (covers_iff 3).mpr fun _ _ _ _ h => three h (H _ _ _ _ h)

end PentMix.Table.Signs
