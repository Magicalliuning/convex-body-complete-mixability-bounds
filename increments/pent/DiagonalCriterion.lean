import DiagonalArrays

/-! Arithmetic choices for the two crossing chords and the remaining
vertex. The code does not depend on any continuous price function. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Diagonal

variable {P : Set E} {p : Fin 5 → E} {m : ℕ} {ι κ : Type}

def oneRow (x : E) (_ : Unit) : Fin 1 → E := fun _ => x
def oneCode (_ : E) (_ : Unit) : Prop := True

def single (P : Set E) : Scheme P 1 Unit where
  rows := oneRow
  ok := oneCode
  exists_code := fun _ _ => ⟨(),trivial⟩
  valid := fun _ hx _ _ => ⟨fun _ => hx,by simp [oneRow]⟩

lemma use_rim (hp : IsPentagon P) {q : E} {f : Fin m → E} (h : Rim.Good P q f) :
    f ∈ Dual.slice m P (m • q) :=
  ⟨fun j => hp.1.isClosed.frontier_subset (h.1 j),h.2⟩

def pair (hp : IsPentagon P) (h : Rim.ordered P p) : Scheme P 2 Rim.Code3 where
  rows := Rim.row2 p
  ok := Rim.usable2 p
  exists_code := fun _ => Rim.exists2 hp h
  valid := fun _ _ _ ht => use_rim hp (Rim.good2 hp h ht)

def triple (hp : IsPentagon P) (h : Rim.ordered P p) : Scheme P 3 Rim.Code4 where
  rows := Rim.row3 p
  ok := Rim.usable3 p
  exists_code := fun _ => Rim.exists3 hp h
  valid := fun _ hx _ ht => use_rim hp (Rim.good3 hp h hx ht)

def quad (hp : IsPentagon P) (h : Rim.ordered P p) : Scheme P 4 Rim.Code5 where
  rows := Rim.row4 p
  ok := Rim.usable4 p
  exists_code := fun _ => Rim.exists4 hp h
  valid := fun _ hx _ ht => use_rim hp (Rim.good4 hp h hx ht)

def Test (p : Fin 5 → E) (r : E → ι → Fin m → E) (s : E → κ → Fin (m+1) → E)
    (ok : E → ι → Prop) (ok' : E → κ → Prop) : Prop :=
  ∃ c, usable p m ok ok' c ∧ Pass p (fill p r s c) (locations m)

def Three (p : Fin 5 → E) := Test p oneRow (Rim.row2 p) oneCode (Rim.usable2 p)
def Four (p : Fin 5 → E) := Test p (Rim.row2 p) (Rim.row3 p) (Rim.usable2 p) (Rim.usable3 p)
def Five (p : Fin 5 → E) := Test p (Rim.row3 p) (Rim.row4 p) (Rim.usable3 p) (Rim.usable4 p)

theorem lengths :
    Fintype.card (Unit × Unit × Rim.Code3) = 10 ∧
    Fintype.card (Rim.Code3 × Rim.Code3 × Rim.Code4) = 20000 ∧
    Fintype.card (Rim.Code4 × Rim.Code4 × Rim.Code5) = 160000000 := by
  simp [Rim.Code3,Rim.Code4,Rim.Code5,Rim.Step]

theorem nonempty (hp : IsPentagon P) (h : Rim.ordered P p) (hs : selected p) :
    (∃ c, usable p 1 oneCode (Rim.usable2 p) c) ∧
    (∃ c, usable p 2 (Rim.usable2 p) (Rim.usable3 p) c) ∧
    (∃ c, usable p 3 (Rim.usable3 p) (Rim.usable4 p) c) :=
  ⟨has_codes hp h hs le_rfl (single P) (pair hp h),
    has_codes hp h hs (by decide : 1 ≤ (2:ℕ)) (pair hp h) (triple hp h),
    has_codes hp h hs (by decide : 1 ≤ (3:ℕ)) (triple hp h) (quad hp h)⟩

lemma publish (hp : IsPentagon P) (h : Rim.ordered P p) (hs : selected p) (hm : 1 ≤ m)
    (r : Scheme P m ι) (s : Scheme P (m+1) κ)
    (ht : Test p r.rows s.rows r.ok s.ok) : Published P (m+2) := by
  obtain ⟨c,hc,hw⟩ := ht
  exact (fill_cover hp h hs hm r s c hc).published hp h hw

theorem three (hp : IsPentagon P) (h : Rim.ordered P p) (hs : selected p) (ht : Three p) :
    Published P 3 := publish hp h hs le_rfl (single P) (pair hp h) ht

theorem four (hp : IsPentagon P) (h : Rim.ordered P p) (hs : selected p) (ht : Four p) :
    Published P 4 :=
  publish hp h hs (by decide : 1 ≤ (2:ℕ)) (pair hp h) (triple hp h) ht

theorem five (hp : IsPentagon P) (h : Rim.ordered P p) (hs : selected p) (ht : Five p) :
    Published P 5 :=
  publish hp h hs (by decide : 1 ≤ (3:ℕ)) (triple hp h) (quad hp h) ht

theorem same_shape (hp : IsPentagon P) (h : Rim.ordered P p) (hs : selected p) :
    (∃ n : ℕ, 3 ≤ n ∧ ¬ Published P n) ↔
      (¬ Three p ∧ ¬ Published P 3) ∨ (¬ Four p ∧ ¬ Published P 4) ∨
        (¬ Five p ∧ ¬ Published P 5) := by
  constructor
  · intro hf
    obtain ⟨n,hn,hu,hf⟩ := (bad_count P hp).mp hf
    have hh : ¬ Published P n := fun he => hf ((published_iff hp _).mp he)
    have hcases : n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hcases with rfl|rfl|rfl
    · exact .inl ⟨fun ht => hh (three hp h hs ht),hh⟩
    · exact .inr (.inl ⟨fun ht => hh (four hp h hs ht),hh⟩)
    · exact .inr (.inr ⟨fun ht => hh (five hp h hs ht),hh⟩)
  rintro (hh|hh|hh)
  · exact ⟨3,by decide,hh.2⟩
  · exact ⟨4,by decide,hh.2⟩
  · exact ⟨5,by decide,hh.2⟩

theorem solve (ht : ∀ p : Fin 5 → E, CCW (p 0) (p 1) (p 2) (p 3) (p 4) →
    selected p → Three p ∧ Four p ∧ Five p) : AllPentagons := by
  intro P n hb he hn
  have hp : IsPentagon P := ⟨hb.1,hb.2.1,hb.2.2,he⟩
  obtain ⟨p,h,hs⟩ := select hp
  have ho : CCW (p 0) (p 1) (p 2) (p 3) (p 4) :=
    ⟨h.abc,h.abd,h.abe,h.acd,h.ace,h.ade,h.bcd,h.bce,h.bde,h.cde⟩
  obtain ⟨h₃,h₄,h₅⟩ := ht p ho hs
  by_contra hf
  rcases (same_shape hp h hs).mp ⟨n,hn,hf⟩ with H|H|H
  · exact H.1 h₃
  · exact H.1 h₄
  · exact H.1 h₅

end PentMix.Table.Diagonal
