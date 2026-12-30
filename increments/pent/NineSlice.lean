import CentroidChord

/-! Three excluded points constrain all chords parallel to a pair of contacts. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Nine
open Normalize Slide Chord

variable {P : Set E} {a b : E} {p q x y z t u v : ℝ}

def point (P : Set E) (a b : E) (x y : ℝ) :=
  frame (centroid P) (a-b) (b-centroid P) (xy x y)

def sec (P : Set E) (a b : E) (y : ℝ) :=
  sectionAt (centroid P) (a-b) (b-centroid P) P y

lemma sec_mix (hp : IsPentagon P) {x₁ y₁ x₂ y₂ : ℝ}
    (h₁ : x₁ ∈ sec P a b y₁) (h₂ : x₂ ∈ sec P a b y₂)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1)
    (hx : u*x₁ + v*x₂ = x) (hy : u*y₁ + v*y₂ = y) : x ∈ sec P a b y := by
  change point P a b x₁ y₁ ∈ P at h₁
  change point P a b x₂ y₂ ∈ P at h₂
  change point P a b x y ∈ P
  have he : point P a b x y = u • point P a b x₁ y₁ + v • point P a b x₂ y₂ := by
    rw [point,point,point,frame_xy,frame_xy,frame_xy]
    ext l
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    linear_combination -(centroid P l)*huv - ((a-b) l)*hx - ((b-centroid P) l)*hy
  rw [he]
  exact hp.2.1 h₁ h₂ hu hv huv

lemma sec_interval (hp : IsPentagon P) (hx : x ∈ sec P a b t) (hz : z ∈ sec P a b t) :
    Icc x z ⊆ sec P a b t :=
  (section_convex hp.2.1 _ _ _ _).ordConnected.out hx hz

/-- The numbers p and q are excesses over two ideal contact counts. -/
structure Miss (P : Set E) (a b : E) (p q : ℝ) : Prop where
  hp : IsPentagon P
  ha : a ∈ P
  hb : b ∈ P
  hp₀ : 0 ≤ p
  hq₀ : 0 ≤ q
  lo : 1/2 < p+q
  hi : p+q ≤ 177/200
  neg : -p ∉ sec P a b (-(p+q))
  left : -p/(227/197) ∉ sec P a b ((200/197-(p+q))/(227/197))
  right : (200/197-p)/(227/197) ∉ sec P a b ((200/197-(p+q))/(227/197))

def leftEnd (p q : ℝ) := p/(27/197+(p+q))
def rightEnd (p q : ℝ) := q/(27/197+(p+q))

namespace Miss
variable (h : Miss P a b p q)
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
  let D := 27/197+(p+q)
  have hD : 0 < D := by unfold D; linarith [h.lo]
  have h₀ : 0 ≤ D/(227/197) := by positivity
  have h₁ : 0 ≤ (200/197-(p+q))/(227/197) := by linarith [h.hi]
  have h₂ : D/(227/197)+(200/197-(p+q))/(227/197)=1 := by unfold D; ring
  constructor
  · by_contra! hh
    have ht : -leftEnd p q ∈ sec P a b 0 :=
      sec_interval h.hp hx h.center ⟨hh,neg_nonpos.mpr (div_nonneg h.hp₀ hD.le)⟩
    apply h.left
    refine sec_mix h.hp ht h.at_b h₀ h₁ h₂ ?_ (by ring)
    change D/(227/197) * -(p/D) + _ = _
    have he := div_mul_cancel₀ p hD.ne'
    linear_combination -(197/227)*he
  · by_contra! hh
    have ht : rightEnd p q ∈ sec P a b 0 :=
      sec_interval h.hp h.center hx ⟨div_nonneg h.hq₀ hD.le,hh⟩
    apply h.right
    refine sec_mix h.hp ht h.at_a h₀ h₁ h₂ ?_ (by ring)
    change D/(227/197) * (q/D) + _ = _
    have he := div_mul_cancel₀ q hD.ne'
    linear_combination (197/227)*he

lemma lengths : 0 < leftEnd p q ∧ 0 < rightEnd p q ∧ leftEnd p q + rightEnd p q ≤ 13/15 := by
  have hx := h.side_range h.center
  refine ⟨by linarith only [hx],hx.2,?_⟩
  rw [leftEnd,rightEnd,← add_div,div_le_iff₀ (by linarith [h.lo])]
  linarith only [h.hi]

lemma individual : leftEnd p q ≤ 8/15 ∧ rightEnd p q ≤ 8/15 := by
  have hL : (0-1)/3 ∈ sec P a b 0 :=
    h.front ⟨le_rfl,zero_le_one⟩ (left_mem_Icc.mpr (by norm_num))
  have hR : (1+2*0)/3 ∈ sec P a b 0 :=
    h.front ⟨le_rfl,zero_le_one⟩ (right_mem_Icc.mpr (by norm_num))
  constructor <;> linarith only [h.side_range hL,h.side_range hR,h.lengths.2.2]

lemma below (ht : 0 ≤ t) (hx : x ∈ sec P a b (-t)) :
    -(1+t)*leftEnd p q < x ∧ x+t < (1+t)*rightEnd p q := by
  have hd : 0 < 1+t := by linarith
  have hu : 0 ≤ 1/(1+t) := by positivity
  have hv : 0 ≤ t/(1+t) := by positivity
  have huv : 1/(1+t)+t/(1+t)=1 := by rw [← add_div,div_self hd.ne']
  have hl := (h.side_range (sec_mix h.hp hx h.at_b (x:=x/(1+t)) hu hv huv
    (by ring) (by ring))).1
  have hr := (h.side_range (sec_mix h.hp hx h.at_a (x:=(x+t)/(1+t)) hu hv huv
    (by ring) (by ring))).2
  rw [lt_div_iff₀ hd] at hl
  rw [div_lt_iff₀ hd] at hr
  constructor <;> linarith only [hl,hr]

lemma base_width (ht : 0 ≤ t) (hx : x ∈ sec P a b (-t)) (hz : z ∈ sec P a b (-t)) :
    z-x ≤ 13/15 - (2/15)*t := by
  have h₁ := h.below ht hx
  have h₂ := h.below ht hz
  linarith only [h₁.1,h₂.2,mul_le_mul_of_nonneg_left h.lengths.2.2
    (show 0 ≤ 1+t by linarith)]

end Miss
end PentMix.Table.Nine
