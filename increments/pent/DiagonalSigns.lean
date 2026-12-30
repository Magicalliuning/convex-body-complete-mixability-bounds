import TwoDiagonals
import SkipNormalize

/-! Rotate to one of two sign patterns at a distinguished vertex.
Normalize the two neighboring ears by the area of the opposite triangle.
No maximality assumptions are needed in this chart. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Signs
open Normalize Diagonal

variable {P : Set E} {o a b c d : E} {u v p q : ℝ}

def isolated (o a b c d : E) :=
  ¬ safe o a b c d ∧ ¬ safe c d o a b ∧ safe a b c d o ∧ safe b c d o a

def triple (o a b c d : E) :=
  safe o a b c d ∧ safe c d o a b ∧ safe d o a b c

theorem rotate (hp : IsPentagon P) :
    ∃ o a b c d, Cycle P o a b c d ∧ (isolated o a b c d ∨ triple o a b c d) := by
  obtain ⟨o,a,b,c,d,h,ha,hb⟩ := choose_pair hp
  by_cases hc : safe b c d o a
  · exact ⟨b,c,d,o,a,h.next.next,.inr ⟨hc,ha,hb⟩⟩
  by_cases ho : safe d o a b c
  · exact ⟨a,b,c,d,o,h.next,.inr ⟨hb,ho,ha⟩⟩
  exact ⟨d,o,a,b,c,h.next.next.next.next,.inl ⟨ho,hc,ha,hb⟩⟩

def z (u v p q : ℝ) := u*v-p*q
def left (u v p q : ℝ) := p*(q+u-z u v p q)-q*(1+q-v)
def right (u v p q : ℝ) := q*(p+v-z u v p q)-p*(1+p-u)
def middle (u v p q : ℝ) := z u v p q-(1+p-u)*(1+q-v)

structure Strict (u v p q : ℝ) : Prop where
  u0 : 0 < u
  v0 : 0 < v
  p0 : 0 < p
  q0 : 0 < q
  u1 : u < 1+p
  v1 : v < 1+q
  z0 : 0 < z u v p q

lemma Strict.smaller (h : Strict u v p q) : z u v p q < 1+p+q := by
  have he := mul_lt_mul h.u1 h.v1.le h.v0 (by linarith only [h.p0])
  unfold z
  linarith only [he]

theorem Strict.ordered (h : Strict u v p q) : Local.positive (Skip.model u v p q) := by
  change CCW (xy 0 0) (xy u (-p)) (xy 1 0) (xy 0 1) (xy (-q) v)
  have hz := h.z0
  unfold z at hz
  constructor <;> rw [Skip.dxy]
  · linarith only [h.p0]
  · linarith only [h.u0]
  · linarith only [hz]
  · norm_num
  · linarith only [h.v0]
  · linarith only [h.q0]
  · linarith only [h.u1]
  · linarith only [mul_pos h.p0 (sub_pos.mpr h.v1),mul_pos h.v0 (sub_pos.mpr h.u1)]
  · linarith only [mul_pos h.q0 (sub_pos.mpr h.u1),mul_pos h.u0 (sub_pos.mpr h.v1)]
  · linarith only [h.v1]

lemma Strict.pent (h : Strict u v p q) : IsPentagon (Skip.core u v p q) :=
  CCW.isPentagon h.ordered

lemma Strict.mirror (h : Strict u v p q) : Strict v u q p :=
  ⟨h.v0,h.u0,h.q0,h.p0,h.v1,h.u1,by simpa only [z,mul_comm] using h.z0⟩

lemma difference (u v p q : ℝ) :
    left u v p q - right u v p q = (p-q)*(1+p+q-z u v p q) := by
  unfold left right
  ring

theorem Strict.comp (h : Strict u v p q) (hd : q ≤ p) : right u v p q ≤ left u v p q :=
  sub_nonneg.mp ((difference u v p q).symm ▸
    mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr h.smaller.le))

def Pattern (u v p q : ℝ) :=
  (left u v p q ≤ 0 ∧ right u v p q ≤ 0) ∨
  (0 < left u v p q ∧ 0 < right u v p q ∧ 0 < middle u v p q)

lemma mirror (h : Pattern u v p q) : Pattern v u q p := by
  have h₁ : left v u q p = right u v p q := by unfold left right z;ring
  have h₂ : right v u q p = left u v p q := by unfold left right z;ring
  have h₃ : middle v u q p = middle u v p q := by unfold middle z;ring
  rw [Pattern,h₁,h₂,h₃]
  rcases h with h|h
  · exact Or.inl h.symm
  exact Or.inr ⟨h.2.1,h.1,h.2.2⟩

structure Domain (u v p q : ℝ) : Prop extends Strict u v p q where
  dir : q ≤ p
  shape : left u v p q ≤ 0 ∨ 0 < right u v p q ∧ 0 < middle u v p q

lemma domain (h : Strict u v p q) (hd : q ≤ p) (hs : Pattern u v p q) : Domain u v p q :=
  ⟨h,hd,hs.imp (fun hv => hv.1) (fun hv => hv.2)⟩

lemma Domain.pattern (h : Domain u v p q) : Pattern u v p q := by
  have hh := h.toStrict.comp h.dir
  rcases h.shape with hn|hp
  · exact Or.inl ⟨hn,hh.trans hn⟩
  exact Or.inr ⟨hp.1.trans_le hh,hp⟩

end PentMix.Table.Signs
