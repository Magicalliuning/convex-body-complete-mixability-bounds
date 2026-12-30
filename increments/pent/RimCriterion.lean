import RimWords
import Force

/-! A common finite linear test for three, four and five copies.
All auxiliary letters can be constrained to the frontier. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Rim
open Local

variable {P : Set E} {p : Fin 5 → E} {n : ℕ}

structure Inscribed (P : Set E) (p : Fin 5 → E) (n : ℕ) (X : Fin 5 → Fin n → E) : Prop where
  vertex : ∀ j, ∃ i, X j i = p j
  rim : ∀ j i, X j i = p j ∨ X j i ∈ frontier P
  valid : ∀ j, X j ∈ Dual.slice n P (n • centroid P)

theorem has_columns (hp : IsPentagon P) (hm : ∀ j, p j ∈ P) (hn : 3 ≤ n) :
    ∃ X, Inscribed P p n X := by
  choose X h₁ h₂ h₃ using fun j => anchored hp (hm j) hn
  exact ⟨X,h₁,h₂,h₃⟩

abbrev Index (n : ℕ) := Fin 5 × Fin n

def pos {n : ℕ} (X : Fin 5 → Fin n → E) (j : Index n) := X j.1 j.2

def score {n : ℕ} (X : Fin 5 → Fin n → E) (G : Index n → Index n → ℝ) (i j k : Index n) :=
  (G j k + G k i + G i j) / det (pos X i) (pos X j) (pos X k)

def entry {n : ℕ} (l : Fin 5 → Fin n) (i : Fin 5) : Index n := (i,l i)

structure Bad (X : Fin 5 → Fin n → E) (l : Fin 5 → Fin n)
    (j k : Fin 5) (G : Index n → Index n → ℝ) : Prop where
  skew : ∀ u v, G u v = -G v u
  root : ∀ i, G (entry l 0) i = 0
  pin1 : G (entry l 1) (entry l j) = 0
  pin2 : G (entry l 1) (entry l k) = 0
  boundary : G (entry l 1) (entry l 2) + G (entry l 2) (entry l 3) +
    G (entry l 3) (entry l 4) = -1
  flat : ∀ u v w, det (pos X u) (pos X v) (pos X w) = 0 → G u v + G v w + G w u = 0
  equal : ∀ u v, pos X u = pos X v → ∀ w, G u w = G v w
  rows : ∀ a b c : Fin 5, a ≤ b → b ≤ c → ∀ σ τ : Equiv.Perm (Fin n),
    (∀ i, det (X a i) (X b (σ i)) (X c (τ i)) ≠ 0) →
    0 ≤ ∑ i, score X G (a,i) (b,σ i) (c,τ i)

def legal (P : Set E) (p : Fin 5 → E) (j k : Fin 5) : Prop :=
  det (p 0) (p 1) (p j) ≠ 0 ∧ det (p 0) (p 1) (p k) ≠ 0 ∧
    det (centroid P) (pivot (centroid P) (p 0) (p 1) (p j))
      (pivot (centroid P) (p 0) (p 1) (p k)) ≠ 0

abbrev ordered (P : Set E) (p : Fin 5 → E) := Cycle P (p 0) (p 1) (p 2) (p 3) (p 4)

theorem pivots (h : ordered P p) : ∃ j k, legal P p j k := by
  rcases choices h (centroid P) with e|e|e
  · exact ⟨2,3,h.abc.ne',h.abd.ne',e⟩
  · exact ⟨2,4,h.abc.ne',h.abe.ne',e⟩
  · exact ⟨3,4,h.abd.ne',h.abe.ne',e⟩

theorem forced (hp : IsPentagon P) (h : ordered P p) [NeZero n] (hf : ¬ Published P n)
    {j k : Fin 5} (hl : legal P p j k) {X : Fin 5 → Fin n → E} (hx : Inscribed P p n X)
    (l : Fin 5 → Fin n) (he : ∀ i, X i (l i) = p i) : ∃ G, Bad X l j k G := by
  have hn : ¬ Mix P n := fun hm => hf ((published_iff hp n).mpr hm)
  obtain ⟨F,hF,hp',hv,hb⟩ := force_at hp h hn hl.1 hl.2.1 hl.2.2
  refine ⟨fun u v => F (pos X u) (pos X v),fun _ _ => hF.1 _ _,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp only [entry,pos,he]
    exact hp'.2.1 _
  · simp only [entry,pos,he]
    exact hp'.2.2.1
  · simp only [entry,pos,he]
    exact hp'.2.2.2
  · simp only [entry,pos,he]
    unfold boundary at hb
    linarith only [hb,hp'.2.1 (p 1),hp'.2.1 (p 4),hF.1 (p 0) (p 4)]
  · intro u v w ht
    linarith only [hF.flat ht]
  · intro u v heq w
    rw [heq]
  · intro a b c _ _ σ τ hd
    have perm (q : Fin 5) (π : Equiv.Perm (Fin n)) :
        X q ∘ π ∈ Dual.slice n P (n • centroid P) :=
      ⟨fun i => (hx.valid q).1 (π i), (Equiv.sum_comp π (X q)).trans (hx.valid q).2⟩
    exact hv _ _ _ (hx.valid a) (perm b σ) (perm c τ) hd

/-- The residual condition is a finite system of real linear inequalities
for each fixed selection of boundary coordinates. -/
def Test (P : Set E) (p : Fin 5 → E) (n : ℕ) :=
  ∃ j k, legal P p j k ∧ ∃ X : Fin 5 → Fin n → E, Inscribed P p n X ∧
    ∃ l : Fin 5 → Fin n, (∀ i, X i (l i) = p i) ∧ ∀ G, ¬ Bad X l j k G

theorem Test.published (hp : IsPentagon P) (h : ordered P p) [NeZero n] (ht : Test P p n) :
    Published P n := by
  obtain ⟨j,k,hl,X,hx,l,he,hbad⟩ := ht
  by_contra hf
  obtain ⟨G,hG⟩ := forced hp h hf hl hx l he
  exact hbad G hG

theorem all_three_tests (hp : IsPentagon P) (h : ordered P p)
    (h₃ : Test P p 3) (h₄ : Test P p 4) (h₅ : Test P p 5) :
    ∀ n : ℕ, 3 ≤ n → Published P n := by
  simp_rw [published_iff hp,mix_all_iff]
  exact ⟨(published_iff hp _).mp (h₃.published hp h),
    (published_iff hp _).mp (h₄.published hp h),
    (published_iff hp _).mp (h₅.published hp h)⟩

theorem failure (hp : IsPentagon P) (h : ordered P p)
    (hf : ∃ n, 3 ≤ n ∧ ¬ Published P n) :
    ∃ n ∈ Icc (3:ℕ) 5, ¬ Published P n ∧ Fintype.card (Index n) ≤ 25 ∧
      (∃ X, Inscribed P p n X) ∧ (∃ j k, legal P p j k) ∧
      ∀ j k, legal P p j k → ∀ X, Inscribed P p n X →
        ∀ l : Fin 5 → Fin n, (∀ i, X i (l i) = p i) → ∃ G, Bad X l j k G := by
  obtain ⟨n,hn,hm,hbad⟩ := (bad_count P hp).mp hf
  let _ : NeZero n := ⟨by omega⟩
  have hfail : ¬ Published P n := fun hv => hbad ((published_iff hp n).mp hv)
  have hs : ∀ i, p i ∈ P := by
    intro i
    fin_cases i
    · exact h.mem
    · exact h.next.mem
    · exact h.next.next.mem
    · exact h.next.next.next.mem
    · exact h.next.next.next.next.mem
  exact ⟨n,⟨hn,hm⟩,hfail,by simp [Index]; omega,has_columns hp hs hn,pivots h,
    fun _ _ hl _ hx => forced hp h hfail hl hx⟩

end PentMix.Table.Rim
