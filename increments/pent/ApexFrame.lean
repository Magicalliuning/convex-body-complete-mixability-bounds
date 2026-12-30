import TwoDiagonals
import SkipNormalize

/-! A four-parameter chart without mixed shape restrictions. Select a
side whose strict opposite support occurs at the middle vertex of the
complementary chain. Such a side must exist by parity. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Apex
open Normalize Skip

variable {P : Set E} {o a b c d : E}

def peak (o a b c d : E) := det a b c < det o b c ∧ det b c d < det o b c

lemma either_side (h : Cycle P o a b c d) :
    det a b c < det o b c ∨ det b c d < det o b c := by
  have he := Diagonal.upper h.next.next.next.next
  rw [← det_next d b c] at he
  exact he.symm

lemma alternate (hn : ∀ o a b c d, Cycle P o a b c d → ¬ peak o a b c d)
    (h : Cycle P o a b c d) :
    (det o b c ≤ det a b c) ↔ ¬ (det c o a ≤ det d o a) := by
  have he : (det o b c ≤ det a b c) ↔ det c o a ≤ det o a b := by
    rw [← det_next c o a]
    constructor <;> intro hv <;> linarith only [Diagonal.split o a b c,hv]
  rw [he,not_le]
  have hc := h.next.next.next
  constructor
  · intro hv
    exact (either_side hc).resolve_right (not_lt.mpr hv)
  exact fun hv => le_of_not_gt (fun hg => hn _ _ _ _ _ hc ⟨hv,hg⟩)

lemma odd {A B C D E : Prop} (h₁ : A ↔ ¬B) (h₂ : B ↔ ¬C) (h₃ : C ↔ ¬D)
    (h₄ : D ↔ ¬E) (h₅ : E ↔ ¬A) : False := by
  have hh : A ↔ ¬ A := by
    calc
      A ↔ ¬B := h₁
      _ ↔ C := by rw [h₂,not_not]
      _ ↔ ¬D := h₃
      _ ↔ E := by rw [h₄,not_not]
      _ ↔ ¬A := h₅
  have ha : ¬A := fun h => hh.mp h h
  exact ha (hh.mpr ha)

theorem apex (hp : IsPentagon P) : ∃ o a b c d, Cycle P o a b c d ∧ peak o a b c d := by
  obtain ⟨o,a,b,c,d,h⟩ := exists_cycle hp
  by_contra! hn
  exact odd (alternate hn h) (alternate hn h.next.next.next) (alternate hn h.next)
    (alternate hn h.next.next.next.next) (alternate hn h.next.next)

def body (r s p q : ℝ) := core (r+p) (s+q) p q

lemma convex {r s p q : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1)
    (hp : 0 < p) (hq : 0 < q) :
    Local.positive (model (r+p) (s+q) p q) := by
  change CCW (xy 0 0) (xy (r+p) (-p)) (xy 1 0) (xy 0 1) (xy (-q) (s+q))
  constructor <;> rw [dxy]
  · linarith only [hp]
  · linarith only [hr.1,hp]
  · linarith only [mul_pos hr.1 hs.1,mul_pos hp hs.1,mul_pos hr.1 hq]
  · norm_num
  · linarith only [hs.1,hq]
  · linarith only [hq]
  · linarith only [hr.2]
  · linarith only [mul_pos hp (sub_pos.mpr hs.2),
      mul_pos (add_pos hs.1 hq) (sub_pos.mpr hr.2)]
  · linarith only [mul_pos hq (sub_pos.mpr hr.2),
      mul_pos (add_pos hr.1 hp) (sub_pos.mpr hs.2)]
  · linarith only [hs.2]

theorem normalize (hp : IsPentagon P) :
    ∃ r ∈ Ioo (0:ℝ) 1, ∃ s ∈ Ioo (0:ℝ) 1, ∃ p > (0:ℝ), ∃ q > (0:ℝ),
      ∃ x u v : E, det 0 u v ≠ 0 ∧ frame x u v '' body r s p q = P := by
  obtain ⟨o,a,b,c,d,h,h₁,h₂⟩ := apex hp
  let T := det o b c
  have ht : 0 < T := h.acd
  let p := det o a b / T
  let q := det o c d / T
  let r := (T-det a b c)/T
  let s := (T-det b c d)/T
  have hr : r ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr h₁) ht,(div_lt_one ht).mpr (sub_lt_self _ h.bcd)⟩
  have hs : s ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr h₂) ht,(div_lt_one ht).mpr (sub_lt_self _ h.cde)⟩
  have hu : r+p = det o a c/T := by
    unfold r p
    rw [← add_div]
    congr 1
    unfold T
    linarith only [Diagonal.split o a b c]
  have hv : s+q = det o b d/T := by
    unfold s q
    rw [← add_div]
    congr 1
    unfold T
    linarith only [Diagonal.split o b c d]
  refine ⟨r,hr,s,hs,p,div_pos h.abc ht,q,div_pos h.ade ht,o,b-o,c-o,?_,?_⟩
  · have hx : det 0 (b-o) (c-o) = T := by
      simp [T,det,PiLp.sub_apply]
    rw [hx];exact ht.ne'
  rw [body,hu,hv]
  exact Skip.recover hp h

end PentMix.Table.Apex
