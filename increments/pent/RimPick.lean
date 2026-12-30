import RimIntersection

/-! A finite list of line intersections for every prescribed midpoint. -/
noncomputable section
open Set
namespace PentMix.Table.Rim

variable {P : Set E} {p : Fin 5 → E} {q x y : E} {i j : Fin 5}

def labels : Fin 10 → Fin 5 × Fin 5 :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

private theorem complete : ∀ i j : Fin 5, i < j → ∃ t : Fin 10, labels t=(i,j) := by
  decide +kernel

def cut (p : Fin 5 → E) (q : E) (i j : Fin 5) :=
  p i + (cross (q+q-p i-p j) (dir p j) / cross (dir p i) (dir p j)) • dir p i

lemma cut_eq (h : ordered P p) (he : x+y = q+q)
    (hx : edge p i x = 0) (hy : edge p j y = 0) (hd : cross (dir p i) (dir p j) ≠ 0) :
    cut p q i j = x := by
  have hi : p i ≠ p (turn i) := fun e => dir_ne h i (sub_eq_zero.mpr e.symm)
  obtain ⟨t,ht⟩ := flat_parameter hi hx
  have hs : x = p i + t • dir p i := by
    rw [ht]
    ext d
    simp only [dir,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    ring
  have hT : cross (q+q-p i-p j) (dir p j) = t * cross (dir p i) (dir p j) := by
    rw [← he,hs]
    simp only [cross,dir,edge,det,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
      PiLp.zero_apply] at hy ⊢
    linear_combination -hy
  rw [cut,hT,mul_div_cancel_right₀ _ hd]
  exact hs.symm

def firstPt (p : Fin 5 → E) (q : E) (t : Fin 10) :=
  cut p q (labels t).1 (labels t).2

def secondPt (p : Fin 5 → E) (q : E) (t : Fin 10) :=
  q+q-firstPt p q t

def PairOK (p : Fin 5 → E) (q : E) (t : Fin 10) : Prop :=
  cross (dir p (labels t).1) (dir p (labels t).2) ≠ 0 ∧
  (∀ i, 0 ≤ edge p i (firstPt p q t)) ∧ (∀ i, 0 ≤ edge p i (secondPt p q t))

lemma valid_lines {t : Fin 10} (ht : PairOK p q t) :
    edge p (labels t).1 (firstPt p q t) = 0 ∧ edge p (labels t).2 (secondPt p q t) = 0 := by
  let a := (labels t).1
  let b := (labels t).2
  have hd : cross (dir p a) (dir p b) ≠ 0 := ht.1
  let k := cross (q+q-p a-p b) (dir p b) / cross (dir p a) (dir p b)
  have he : k * cross (dir p a) (dir p b) = cross (q+q-p a-p b) (dir p b) :=
    div_mul_cancel₀ _ hd
  constructor
  · change edge p a (p a+k • dir p a) = 0
    rw [edge_move]
    simp [edge,cross,det,mul_comm]
  · change edge p b (q+q-(p a+k • dir p a)) = 0
    simp only [edge,cross,det,dir,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
      PiLp.zero_apply] at he ⊢
    linear_combination he

lemma PairOK.boundary (hp : IsPentagon P) (h : ordered P p) {t : Fin 10} (ht : PairOK p q t) :
    firstPt p q t ∈ frontier P ∧ secondPt p q t ∈ frontier P := by
  obtain ⟨h₁,h₂⟩ := valid_lines ht
  exact ⟨on_frontier hp h ((sides_iff hp h).mpr ht.2.1) _ h₁,
    on_frontier hp h ((sides_iff hp h).mpr ht.2.2) _ h₂⟩

lemma ordered_pair (hp : IsPentagon P) (h : ordered P p) (hx : x ∈ frontier P)
    (hy : y ∈ frontier P) (he : x+y=q+q) (hi : edge p i x = 0) (hj : edge p j y = 0)
    (hd : cross (dir p i) (dir p j) ≠ 0) (hlt : i < j) :
    ∃ t, PairOK p q t := by
  obtain ⟨t,ht⟩ := complete i j hlt
  have hf : firstPt p q t = x := by rw [firstPt,ht];exact cut_eq h he hi hj hd
  have hl : secondPt p q t = y := by rw [secondPt,hf,← he,add_sub_cancel_left]
  refine ⟨t,?_,?_,?_⟩
  · rw [ht];exact hd
  · rw [hf];exact (sides_iff hp h).mp (hp.1.isClosed.frontier_subset hx)
  · rw [hl];exact (sides_iff hp h).mp (hp.1.isClosed.frontier_subset hy)

theorem pick (hp : IsPentagon P) (h : ordered P p) (hq : q ∈ P) :
    ∃ t : Fin 10, PairOK p q t := by
  obtain ⟨x,hx,y,hy,he,i,j,hi,hj,hd⟩ := transverse_pair hp h hq
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact ordered_pair hp h hx hy he hi hj hd lt
  · exact False.elim (hd (by simp [cross,det]))
  · have hd' : cross (dir p j) (dir p i) ≠ 0 := by rw [cross_flip];exact neg_ne_zero.mpr hd
    exact ordered_pair hp h hy hx ((add_comm y x).trans he) hj hi hd' gt

end PentMix.Table.Rim
