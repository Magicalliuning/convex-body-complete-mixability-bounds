import ThreeColumns

/-! Complete two disjoint diagonals and one remaining vertex by explicit
point lists. The first two columns use one fewer free slot. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Diagonal

variable {P : Set E} {p : Fin 5 → E} {m : ℕ} {ι κ : Type}

def selected (p : Fin 5 → E) :=
  safe (p 0) (p 1) (p 2) (p 3) (p 4) ∧ safe (p 1) (p 2) (p 3) (p 4) (p 0)

theorem select (hp : IsPentagon P) : ∃ p, Rim.ordered P p ∧ selected p := by
  obtain ⟨a,b,c,d,e,h,h₁,h₂⟩ := choose_pair hp
  exact ⟨![a,b,c,d,e],h,h₁,h₂⟩

def aim (p : Fin 5 → E) (i j : Fin 5) (m : ℕ) :=
  (1-1/(m:ℝ)) • Rim.mean p + (1/(m:ℝ)) • ((3:ℕ) • Rim.mean p - p i - p j)

lemma aim_ok (hp : IsPentagon P) (h : Rim.ordered P p) (i j : Fin 5)
    (hw : third P (p i) (p j) ∈ P) (hm : 1 ≤ m) :
    aim p i j m ∈ P ∧ p i + (p j + m • aim p i j m) = (m+2) • centroid P := by
  have ha := Rim.reduced_target hp (Pair.centroid_mem hp) hw hm
  rw [aim,Rim.mean_eq hp h]
  refine ⟨ha.1,?_⟩
  have hu := ha.2
  unfold third at hu
  rw [add_smul,two_smul,eq_sub_of_add_eq hu]
  rw [show (3:ℕ) • centroid P = centroid P + centroid P + centroid P by
        rw [show (3:ℕ) = 2+1 from rfl,add_smul,one_smul,two_smul]]
  abel

structure Scheme (P : Set E) (m : ℕ) (ι : Type) where
  rows : E → ι → Fin m → E
  ok : E → ι → Prop
  exists_code : ∀ x ∈ P, ∃ t, ok x t
  valid : ∀ x ∈ P, ∀ t, ok x t → rows x t ∈ Dual.slice m P (m • x)

def locations (m : ℕ) : Fin 5 → Index (m+2) :=
  ![(0,0),(1,0),(0,1),(1,1),(2,0)]

def fill (p : Fin 5 → E) (r : E → ι → Fin m → E) (s : E → κ → Fin (m+1) → E)
    (c : ι × ι × κ) : Fin 3 → Fin (m+2) → E :=
  ![Fin.cons (p 0) (Fin.cons (p 2) (r (aim p 0 2 m) c.1)),
    Fin.cons (p 1) (Fin.cons (p 3) (r (aim p 1 3 m) c.2.1)),
    Fin.cons (p 4) (s (Rim.target p 4 (m+1)) c.2.2)]

def usable (p : Fin 5 → E) (m : ℕ) (ok : E → ι → Prop) (ok' : E → κ → Prop)
    (c : ι × ι × κ) :=
  ok (aim p 0 2 m) c.1 ∧ ok (aim p 1 3 m) c.2.1 ∧ ok' (Rim.target p 4 (m+1)) c.2.2

lemma aims (hp : IsPentagon P) (h : Rim.ordered P p) (hs : selected p) (hm : 1 ≤ m) :
    (aim p 0 2 m ∈ P ∧ p 0+(p 2+m • aim p 0 2 m) = (m+2) • centroid P) ∧
    (aim p 1 3 m ∈ P ∧ p 1+(p 3+m • aim p 1 3 m) = (m+2) • centroid P) ∧
    (Rim.target p 4 (m+1) ∈ P ∧ p 4+(m+1) • Rim.target p 4 (m+1) = (m+2) • centroid P) :=
  ⟨aim_ok hp h _ _ (interior_subset (inside hp h hs.1)) hm,
    aim_ok hp h _ _ (interior_subset (inside hp h.next hs.2)) hm,
    Rim.target_ok hp h 4 (by omega)⟩

lemma pre {q v : E} {a : Fin m → E} (hq : q ∈ P) (ha : a ∈ Dual.slice m P v) :
    Fin.cons q a ∈ Dual.slice (m+1) P (q+v) := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hq
    · simpa only [Fin.cons_succ] using ha.1 j
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,ha.2]

theorem has_codes (hp : IsPentagon P) (h : Rim.ordered P p) (hs : selected p)
    (hm : 1 ≤ m) (r : Scheme P m ι) (s : Scheme P (m+1) κ) :
    ∃ c, usable p m r.ok s.ok c := by
  obtain ⟨a,b,d⟩ := aims hp h hs hm
  obtain ⟨i,hi⟩ := r.exists_code _ a.1
  obtain ⟨j,hj⟩ := r.exists_code _ b.1
  obtain ⟨k,hk⟩ := s.exists_code _ d.1
  exact ⟨(i,j,k),hi,hj,hk⟩

theorem fill_cover (hp : IsPentagon P) (h : Rim.ordered P p) (hs : selected p)
    (hm : 1 ≤ m) (r : Scheme P m ι) (s : Scheme P (m+1) κ)
    (c : ι × ι × κ) (hu : usable p m r.ok s.ok c) :
    Cover P p (fill p r.rows s.rows c) (locations m) := by
  obtain ⟨a,b,d⟩ := aims hp h hs hm
  constructor
  · intro i
    fin_cases i <;> rfl
  intro i
  fin_cases i
  · have he := pre h.mem (pre h.next.next.mem (r.valid _ a.1 _ hu.1))
    rw [a.2] at he
    exact he
  · have he := pre h.next.mem (pre h.next.next.next.mem (r.valid _ b.1 _ hu.2.1))
    rw [b.2] at he
    exact he
  · have he := pre h.next.next.next.next.mem (s.valid _ d.1 _ hu.2.2)
    rw [d.2] at he
    exact he

end PentMix.Table.Diagonal
