import RimPick

/-! Explicit, finite columns of each of the three short lengths. -/
noncomputable section
open Set
namespace PentMix.Table.Rim

variable {P : Set E} {p : Fin 5 → E} {x : E}

def mean (p : Fin 5 → E) :=
  (1/3:ℝ) • (p 0+fanLeft (p 0) (p 1) (p 2) (p 3) (p 4)+fanRight (p 0) (p 1) (p 2) (p 3) (p 4))

lemma mean_eq (hp : IsPentagon P) (h : ordered P p) : mean p = centroid P := by
  rw [mean,h.fan_sum hp,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num

def target (p : Fin 5 → E) (j : Fin 5) (m : ℕ) :=
  (m:ℝ)⁻¹ • ((m+1) • mean p-p j)

lemma target_ok (hp : IsPentagon P) (h : ordered P p) (j : Fin 5) {m : ℕ} (hm : 2 ≤ m) :
    target p j m ∈ P ∧ p j + m • target p j m = (m+1) • centroid P := by
  obtain ⟨_,_,_,hc⟩ := side h j
  obtain ⟨z,hz,he⟩ := residual hp hc.mem hm
  have hn : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have e : target p j m = z := by
    rw [target,mean_eq hp h,← he,add_sub_cancel_left,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hn]
  rw [e]
  exact ⟨hz,he⟩

abbrev Step := Fin 10 × Bool
abbrev Code3 := Fin 10
abbrev Code4 := Step × Code3
abbrev Code5 := Step × Code4

def tip (p : Fin 5 → E) (q : E) (e : Step) :=
  if e.2 then firstPt p q e.1 else secondPt p q e.1

def other (p : Fin 5 → E) (q : E) (e : Step) :=
  if e.2 then secondPt p q e.1 else firstPt p q e.1

def advance (p : Fin 5 → E) (q : E) (e : Step) (m : ℕ) :=
  (1-1/(m:ℝ)) • q + (1/(m:ℝ)) • other p q e

lemma PairOK.step (hp : IsPentagon P) (h : ordered P p) {e : Step}
    (he : PairOK p x e.1) (hx : x ∈ P) {m : ℕ} (hm : 1 ≤ m) :
    tip p x e ∈ frontier P ∧ advance p x e m ∈ P ∧
      tip p x e + m • advance p x e m = (m+1) • x := by
  obtain ⟨h₁,h₂⟩ := he.boundary hp h
  have ha : tip p x e ∈ frontier P ∧ other p x e ∈ frontier P ∧
      tip p x e + other p x e = x+x := by
    unfold tip other
    split
    · exact ⟨h₁,h₂,by rw [secondPt];abel⟩
    · exact ⟨h₂,h₁,by rw [secondPt,sub_add_cancel]⟩
  have hz : other p x e ∈ P := hp.1.isClosed.frontier_subset ha.2.1
  obtain ⟨ht,ht'⟩ := reduced_target hp hx hz hm
  refine ⟨ha.1,ht,?_⟩
  rw [add_smul,one_smul,advance,eq_sub_of_add_eq ht',show other p x e = x+x-tip p x e by rw [← ha.2.2,add_sub_cancel_left]]
  abel

def row2 (p : Fin 5 → E) (q : E) (t : Code3) : Fin 2 → E :=
  ![firstPt p q t,secondPt p q t]

def row3 (p : Fin 5 → E) (q : E) (t : Code4) : Fin 3 → E :=
  Fin.cons (tip p q t.1) (row2 p (advance p q t.1 2) t.2)

def row4 (p : Fin 5 → E) (q : E) (t : Code5) : Fin 4 → E :=
  Fin.cons (tip p q t.1) (row3 p (advance p q t.1 3) t.2)

def usable2 (p : Fin 5 → E) (q : E) (t : Code3) := PairOK p q t

def usable3 (p : Fin 5 → E) (q : E) (t : Code4) :=
  PairOK p q t.1.1 ∧ usable2 p (advance p q t.1 2) t.2

def usable4 (p : Fin 5 → E) (q : E) (t : Code5) :=
  PairOK p q t.1.1 ∧ usable3 p (advance p q t.1 3) t.2

def Good (P : Set E) (q : E) {m : ℕ} (f : Fin m → E) :=
  (∀ i, f i ∈ frontier P) ∧ ∑ i, f i = m • q

lemma good2 (hp : IsPentagon P) (h : ordered P p) {t : Code3} (ht : usable2 p x t) :
    Good P x (row2 p x t) := by
  obtain ⟨h₁,h₂⟩ := PairOK.boundary hp h ht
  constructor
  · intro i;fin_cases i <;> assumption
  · rw [Fin.sum_univ_two,two_smul]
    change firstPt p x t + (x+x-firstPt p x t) = _
    abel

lemma good3 (hp : IsPentagon P) (h : ordered P p) (hx : x ∈ P) {t : Code4} (ht : usable3 p x t) :
    Good P x (row3 p x t) := by
  obtain ⟨ha,_,he⟩ := PairOK.step hp h (e:=t.1) ht.1 hx (by decide : 1 ≤ (2:ℕ))
  have hb := good2 hp h ht.2
  have hs := prepend hb.1 ha hb.2
  exact ⟨hs.1,hs.2.trans he⟩

lemma good4 (hp : IsPentagon P) (h : ordered P p) (hx : x ∈ P) {t : Code5} (ht : usable4 p x t) :
    Good P x (row4 p x t) := by
  obtain ⟨ha,hb,he⟩ := PairOK.step hp h (e:=t.1) ht.1 hx (by decide : 1 ≤ (3:ℕ))
  have hc := good3 hp h hb ht.2
  have hs := prepend hc.1 ha hc.2
  exact ⟨hs.1,hs.2.trans he⟩

lemma exists2 (hp : IsPentagon P) (h : ordered P p) (hx : x ∈ P) :
    ∃ t : Code3, usable2 p x t := pick hp h hx

lemma exists3 (hp : IsPentagon P) (h : ordered P p) (hx : x ∈ P) :
    ∃ t : Code4, usable3 p x t := by
  obtain ⟨t,ht⟩ := pick hp h hx
  let e : Step := (t,true)
  have hm := (PairOK.step hp h (e:=e) ht hx (by decide : 1 ≤ (2:ℕ))).2.1
  obtain ⟨s,hs⟩ := exists2 hp h hm
  exact ⟨(e,s),ht,hs⟩

lemma exists4 (hp : IsPentagon P) (h : ordered P p) (hx : x ∈ P) :
    ∃ t : Code5, usable4 p x t := by
  obtain ⟨t,ht⟩ := pick hp h hx
  let e : Step := (t,true)
  have hm := (PairOK.step hp h (e:=e) ht hx (by decide : 1 ≤ (3:ℕ))).2.1
  obtain ⟨s,hs⟩ := exists3 hp h hm
  exact ⟨(e,s),ht,hs⟩

end PentMix.Table.Rim
