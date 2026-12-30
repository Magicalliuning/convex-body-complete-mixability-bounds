import TripleRows

/-! The ordinary three-copy screen and the replacement screen both use
triples. Each midpoint needs at most ten side choices. -/
noncomputable section
open Set
open scoped Classical
namespace PentMix.Replace
open Table

variable {P : Set E} {p : Fin 5 → E}

abbrev Jump := Fin 5 × Bool
abbrev Site := Fin 5 ⊕ Unit ⊕ (Fin 5 × Bool) ⊕ (Jump × Bool)
abbrev Pick := (Fin 5 → Fin 10) × (Jump → Fin 5 × Fin 5)

def center (p : Fin 5 → E) (j : Fin 5) : E :=
  (1/2:ℝ) • p j + (1/2:ℝ) • Rim.mean p

def valid (p : Fin 5 → E) (t : Pick) :=
  ∀ j, Rim.PairOK p (center p j) (t.1 j)

/-- y is a trial point on side i for the constraint y + p j - g on side k.
A failed trial returns the always valid choice y = g. -/
def jump (p : Fin 5 → E) (j : Fin 5) (ik : Fin 5 × Fin 5) : E :=
  let y := Rim.cut p (p ik.2 + (1/2:ℝ) • (Rim.mean p - p j)) ik.1 ik.2
  if (∀ i, 0 ≤ Rim.edge p i y) ∧ (∀ i, 0 ≤ Rim.edge p i (y + p j - Rim.mean p))
    then y else Rim.mean p

def site (p : Fin 5 → E) (t : Pick) : Site → E
  | .inl j => p j
  | .inr (.inl _) => Rim.mean p
  | .inr (.inr (.inl (j,true))) => Rim.firstPt p (center p j) (t.1 j)
  | .inr (.inr (.inl (j,false))) => Rim.secondPt p (center p j) (t.1 j)
  | .inr (.inr (.inr (j,true))) => jump p j.1 (t.2 j)
  | .inr (.inr (.inr (j,false))) => jump p j.1 (t.2 j) + p j.1 - Rim.mean p

def pairCol (j : Fin 5) : Fin 3 → Site :=
  ![.inr (.inr (.inl (j,true))),.inr (.inr (.inl (j,false))),.inl j]

def jumpCol (j : Jump) : Fin 3 → Site :=
  ![.inl j.1,.inr (.inr (.inr (j,true))),.inr (.inr (.inr (j,false)))]

def fixedCol (j : Site) : Fin 3 → Site := ![j,.inr (.inl ()),j]

def Signed (p : Fin 5 → E) : Prop :=
  ∃ t, valid p t ∧ arrayTest (site p t) Sum.inl (Rim.mean p)

theorem size : Fintype.card Site = 36 ∧ Fintype.card Pick = 10^5 * 25^10 := by
  simp [Site,Pick,Jump]

lemma vertex (h : Rim.ordered P p) (j : Fin 5) : p j ∈ P := by
  obtain ⟨_,_,_,hc⟩ := Rim.side h j
  exact hc.mem

theorem exists_pick (hp : IsPentagon P) (h : Rim.ordered P p) : ∃ t, valid p t := by
  have hm (j : Fin 5) : center p j ∈ P := by
    rw [center,Rim.mean_eq hp h]
    exact hp.2.1 (vertex h j) (Pair.centroid_mem hp) (by norm_num) (by norm_num) (by norm_num)
  choose t ht using fun j => Rim.pick hp h (hm j)
  exact ⟨(t,fun _ => (0,0)),ht⟩

lemma jump_mem (hp : IsPentagon P) (h : Rim.ordered P p) (j : Fin 5) (ik : Fin 5 × Fin 5) :
    jump p j ik ∈ P ∧ jump p j ik + p j - Rim.mean p ∈ P := by
  unfold jump
  dsimp only
  split
  · next hh => exact ⟨(Rim.sides_iff hp h).mpr hh.1,(Rim.sides_iff hp h).mpr hh.2⟩
  · rw [add_comm,add_sub_cancel_right,Rim.mean_eq hp h]
    exact ⟨Pair.centroid_mem hp,vertex h j⟩

lemma site_mem (hp : IsPentagon P) (h : Rim.ordered P p) {t : Pick} (ht : valid p t) :
    ∀ i, site p t i ∈ P := by
  rintro (j|(_|(⟨j,b⟩|⟨j,b⟩)))
  · exact vertex h j
  · change Rim.mean p ∈ P
    rw [Rim.mean_eq hp h]
    exact Pair.centroid_mem hp
  · have hh := Rim.PairOK.boundary hp h (ht j)
    cases b
    · exact hp.1.isClosed.frontier_subset hh.2
    · exact hp.1.isClosed.frontier_subset hh.1
  have hh := jump_mem hp h j.1 (t.2 j)
  cases b
  · exact hh.2
  · exact hh.1

lemma pairCol_balanced (p : Fin 5 → E) (t : Pick) (j : Fin 5) :
    balanced (site p t) (Rim.mean p) (pairCol j) := by
  change Rim.firstPt p (center p j) (t.1 j) + Rim.secondPt p (center p j) (t.1 j) = p j + Rim.mean p
  rw [Rim.secondPt]
  have he : center p j + center p j = p j + Rim.mean p := by
    unfold center
    rw [add_add_add_comm,← add_smul,← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul,one_smul]
  rw [he]
  abel

lemma jumpCol_balanced (p : Fin 5 → E) (t : Pick) (j : Jump) :
    balanced (site p t) (Rim.mean p) (jumpCol j) := by
  change p j.1 + jump p j.1 (t.2 j) = jump p j.1 (t.2 j) + p j.1 - Rim.mean p + Rim.mean p
  abel

lemma fixedCol_balanced (p : Fin 5 → E) (t : Pick) (j : Site) :
    balanced (site p t) (Rim.mean p) (fixedCol j) := rfl

theorem Signed.law (hs : Signed p) (hp : IsPentagon P) (h : Rim.ordered P p) :
    Law P (forward P) := by
  obtain ⟨t,ht,he⟩ := hs
  rw [Rim.mean_eq hp h] at he
  have hb := bound_of_arrays hp h (site_mem hp h ht) (e:=Sum.inl) (fun _ => rfl) he
  exact hb.law hp (continuous_id.add continuous_const)

theorem two_tests (hp : IsPentagon P) (h : Rim.ordered P p) (h₃ : Rim.Three p)
    (hs : Signed p) : ∀ n : ℕ, 3 ≤ n → Published P n :=
  all_of_triples hp ((back_iff hp).mpr (Rim.three hp h h₃)) (hs.law hp h)

theorem three_variables
    (hc : ∀ p : Fin 5 → E, CCW (p 0) (p 1) (p 2) (p 3) (p 4) → Rim.Three p ∧ Signed p) :
    AllPentagons := by
  intro P n hb he hn
  have hp : IsPentagon P := ⟨hb.1,hb.2.1,hb.2.2,he⟩
  obtain ⟨a,b,c,d,e,h⟩ := exists_cycle hp
  let p : Fin 5 → E := ![a,b,c,d,e]
  obtain ⟨h₃,hs⟩ := hc p
    ⟨h.abc,h.abd,h.abe,h.acd,h.ace,h.ade,h.bcd,h.bce,h.bde,h.cde⟩
  exact two_tests hp (p:=p) h h₃ hs n hn

end PentMix.Replace
