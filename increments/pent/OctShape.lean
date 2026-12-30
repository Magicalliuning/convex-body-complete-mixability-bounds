import NineSlice

/-! Geometry of the three excluded sites in coordinates of two contacts. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Eight
open Normalize Slide Chord
open PentMix.Table.Nine (point sec sec_mix sec_interval)

variable {P : Set E} {a b : E} {p q t x z L R : ℝ}

def dsum (p q : ℝ) := (939/1000:ℝ)*(p+q)
def spanY (p q : ℝ) := (1+2*dsum p q)/3
def height (p q : ℝ) := 1-spanY p q
def aimL (p : ℝ) := -(2/3:ℝ)*(939/1000)*p
def aimR (p : ℝ) := (2/3:ℝ)*(1-(939/1000)*p)

/-- Excesses are expressed in units of 939/1000. -/
structure Excluded (P : Set E) (a b : E) (p q : ℝ) : Prop where
  hp : IsPentagon P
  ha : a ∈ P
  hb : b ∈ P
  hp₀ : 0 ≤ p
  hq₀ : 0 ≤ q
  lo : 1/2 < p+q
  hi : p+q ≤ 1000/939
  neg : -p ∉ sec P a b (-(p+q))
  left : -p/(1050/939) ∉ sec P a b ((1000/939-(p+q))/(1050/939))
  right : (1000/939-p)/(1050/939) ∉ sec P a b ((1000/939-(p+q))/(1050/939))

def leftEnd (p q : ℝ) := p/(50/939+(p+q))
def rightEnd (p q : ℝ) := q/(50/939+(p+q))

namespace Excluded
variable (h : Excluded P a b p q)
include h

lemma center : 0 ∈ sec P a b 0 := by
  change point P a b 0 0 ∈ P
  simp only [point,frame_xy,zero_smul,add_zero]
  exact Pair.centroid_mem h.hp

lemma at_a : 1 ∈ sec P a b 1 := by
  change point P a b 1 1 ∈ P
  rw [point,frame_xy,one_smul,one_smul,show centroid P+(a-b)+(b-centroid P)=a by abel]
  exact h.ha

lemma at_b : 0 ∈ sec P a b 1 := by
  change point P a b 0 1 ∈ P
  rw [point,frame_xy,zero_smul,one_smul,add_zero,show centroid P+(b-centroid P)=b by abel]
  exact h.hb

lemma back_a : -1/2 ∈ sec P a b (-1/2) := by
  change point P a b (-1/2) (-1/2) ∈ P
  have e : point P a b (-1/2) (-1/2) = (1/2:ℝ) • ((3:ℕ) • centroid P - a) := by
    rw [point,frame_xy]
    ext i
    simp only [← Nat.cast_smul_eq_nsmul ℝ,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,
      smul_eq_mul,Nat.cast_ofNat]
    ring
  rw [e]
  exact Chord.mate h.hp h.ha

lemma back_b : 0 ∈ sec P a b (-1/2) := by
  change point P a b 0 (-1/2) ∈ P
  have e : point P a b 0 (-1/2) = (1/2:ℝ) • ((3:ℕ) • centroid P - b) := by
    rw [point,frame_xy]
    ext i
    simp only [← Nat.cast_smul_eq_nsmul ℝ,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,
      smul_eq_mul,Nat.cast_ofNat]
    ring
  rw [e]
  exact Chord.mate h.hp h.hb

lemma front (ht : t ∈ Icc (0:ℝ) 1) :
    Icc ((t-1)/3) ((1+2*t)/3) ⊆ sec P a b t := by
  have hu : 0 ≤ 2*(1-t)/3 := by linarith [ht.2]
  have hv : 0 ≤ (1+2*t)/3 := by linarith [ht.1]
  apply sec_interval h.hp
  · exact sec_mix h.hp h.back_a h.at_b hu hv (by ring) (by ring) (by ring)
  · exact sec_mix h.hp h.back_b h.at_a hu hv (by ring) (by ring) (by ring)

lemma side_range (hx : x ∈ sec P a b 0) :
    -leftEnd p q < x ∧ x < rightEnd p q := by
  let D := 50/939+(p+q)
  have hD : 0 < D := by unfold D; linarith [h.lo]
  have h₀ : 0 ≤ D/(1050/939) := by positivity
  have h₁ : 0 ≤ (1000/939-(p+q))/(1050/939) := by linarith [h.hi]
  have h₂ : D/(1050/939)+(1000/939-(p+q))/(1050/939)=1 := by unfold D; ring
  constructor
  · by_contra! hh
    have ht : -leftEnd p q ∈ sec P a b 0 :=
      sec_interval h.hp hx h.center ⟨hh,neg_nonpos.mpr (div_nonneg h.hp₀ hD.le)⟩
    apply h.left
    refine sec_mix h.hp ht h.at_b h₀ h₁ h₂ ?_ (by ring)
    change D/(1050/939) * -(p/D) + _ = _
    have he := div_mul_cancel₀ p hD.ne'
    linear_combination -(939/1050)*he
  · by_contra! hh
    have ht : rightEnd p q ∈ sec P a b 0 :=
      sec_interval h.hp h.center hx ⟨div_nonneg h.hq₀ hD.le,hh⟩
    apply h.right
    refine sec_mix h.hp ht h.at_a h₀ h₁ h₂ ?_ (by ring)
    change D/(1050/939) * (q/D) + _ = _
    have he := div_mul_cancel₀ q hD.ne'
    linear_combination (939/1050)*he

lemma lengths : 0 < leftEnd p q ∧ 0 < rightEnd p q ∧ leftEnd p q + rightEnd p q ≤ 20/21 := by
  have hx := h.side_range h.center
  refine ⟨by linarith only [hx],hx.2,?_⟩
  rw [leftEnd,rightEnd,← add_div,div_le_iff₀ (by linarith [h.lo])]
  linarith only [h.hi]

lemma independent : det 0 (a-b) (b-centroid P) ≠ 0 := by
  intro hd
  have hn : (0:E) ≠ a-b := by
    intro he
    have hm : 1 ∈ sec P a b 0 := by
      change point P a b 1 0 ∈ P
      rw [point,frame_xy,← he,smul_zero,zero_smul,add_zero,add_zero]
      exact Pair.centroid_mem h.hp
    linarith only [(h.side_range hm).2,h.lengths.1,h.lengths.2.2]
  obtain ⟨k,hk⟩ := flat_parameter hn hd
  rw [smul_zero,zero_add] at hk
  have move {l : ℝ} (hl : l ∈ sec P a b 1) : l+k ∈ sec P a b 0 := by
    change point P a b l 1 ∈ P at hl
    change point P a b (l+k) 0 ∈ P
    rw [point,frame_xy,one_smul,hk] at hl
    rw [point,frame_xy,zero_smul,add_zero,add_smul,← add_assoc]
    exact hl
  linarith only [(h.side_range (move h.at_a)).2,(h.side_range (move h.at_b)).1,h.lengths.2.2]

end Excluded

structure Band (P : Set E) (a b : E) (p q L R : ℝ) : Prop extends Excluded P a b p q where
  zero : sec P a b 0 = Icc (-L) R
  loL : 1/3 ≤ L
  loR : 1/3 ≤ R
  capL : (50/939+(p+q))*L ≤ p
  capR : (50/939+(p+q))*R ≤ q

lemma Excluded.band (h : Excluded P a b p q) : ∃ L R, Band P a b p q L R := by
  obtain ⟨l,r,hl,he⟩ := interval_form
    (section_compact h.independent h.hp.1 (centroid P) 0)
    (section_convex h.hp.2.1 _ _ _ _) (show (sec P a b 0).Nonempty from ⟨0,h.center⟩)
  change sec P a b 0 = Icc l r at he
  have ht := h.front (t:=0) ⟨le_rfl,zero_le_one⟩
  rw [he] at ht
  have hx := ht (left_mem_Icc.mpr (by norm_num))
  have hy := ht (right_mem_Icc.mpr (by norm_num))
  have hd : 0 < 50/939+(p+q) := by linarith [h.lo]
  refine ⟨-l,r,h,by rw [neg_neg,he],by linarith [hx.1],by linarith [hy.2],?_,?_⟩
  · have hh := (h.side_range (show l ∈ sec P a b 0 by rw [he];exact left_mem_Icc.mpr hl)).1
    unfold leftEnd at hh
    rw [mul_comm]
    exact (le_div_iff₀ hd).mp (by linarith only [hh])
  · have hh := (h.side_range (show r ∈ sec P a b 0 by rw [he];exact right_mem_Icc.mpr hl)).2
    rw [mul_comm]
    exact (le_div_iff₀ hd).mp hh.le

def lowX (L y : ℝ) := -L+L*y
def highX (R y : ℝ) := R+(1-R)*y

namespace Band
variable (h : Band P a b p q L R)
include h

lemma bounds : 2/3 ≤ L+R ∧ L+R ≤ 20/21 ∧ 3/5 ≤ spanY p q ∧ spanY p q ≤ 1 := by
  have hv := h.toExcluded.lengths
  have hd : 0 < 50/939+(p+q) := by linarith [h.lo]
  have h₁ : L ≤ leftEnd p q := (le_div_iff₀ hd).mpr (by linarith only [h.capL])
  have h₂ : R ≤ rightEnd p q := (le_div_iff₀ hd).mpr (by linarith only [h.capR])
  unfold spanY dsum
  refine ⟨by linarith [h.loL,h.loR],by linarith [hv.2.2],?_,?_⟩ <;>
    linarith only [h.lo,h.hi]

lemma down (ht : 0 ≤ t) (hx : x ∈ sec P a b (-t)) :
    -(1+t)*L ≤ x ∧ x+t ≤ (1+t)*R := by
  have hd : 0 < 1+t := by linarith
  have hu : 0 ≤ 1/(1+t) := by positivity
  have hv : 0 ≤ t/(1+t) := by positivity
  have huv : 1/(1+t)+t/(1+t)=1 := by rw [← add_div,div_self hd.ne']
  have hl := sec_mix h.hp hx h.toExcluded.at_b (x:=x/(1+t)) (y:=0) hu hv huv (by ring) (by ring)
  have hr := sec_mix h.hp hx h.toExcluded.at_a (x:=(x+t)/(1+t)) (y:=0) hu hv huv (by ring) (by ring)
  rw [h.zero] at hl hr
  have h₁ := (le_div_iff₀ hd).mp hl.1
  have h₂ := (div_le_iff₀ hd).mp hr.2
  constructor <;> linarith only [h₁,h₂]

lemma up (ht : t ∈ Icc (0:ℝ) 1) : Icc (lowX L t) (highX R t) ⊆ sec P a b t := by
  have hL : -L ∈ sec P a b 0 := by rw [h.zero];exact left_mem_Icc.mpr (by linarith [h.loL,h.loR])
  have hR : R ∈ sec P a b 0 := by rw [h.zero];exact right_mem_Icc.mpr (by linarith [h.loL,h.loR])
  apply sec_interval h.hp
  · exact sec_mix h.hp hL h.toExcluded.at_b (sub_nonneg.mpr ht.2) ht.1
      (by ring) (by unfold lowX;ring) (by ring)
  · exact sec_mix h.hp hR h.toExcluded.at_a (sub_nonneg.mpr ht.2) ht.1
      (by ring) (by unfold highX;ring) (by ring)

lemma ratio : (dsum p q + 1/20)*(L+R) ≤ dsum p q := by
  unfold dsum
  linarith only [h.capL,h.capR]

lemma short_side : L+R-(1-(L+R))*spanY p q ≤ 19/20*(L+R) := by
  have hw := h.bounds.2.1
  have he : dsum p q ≤ spanY p q := by unfold spanY dsum; linarith [h.hi]
  linarith only [h.ratio,mul_le_mul_of_nonneg_right he (show 0 ≤ 1-(L+R) by linarith)]

end Band
end PentMix.Table.Eight
