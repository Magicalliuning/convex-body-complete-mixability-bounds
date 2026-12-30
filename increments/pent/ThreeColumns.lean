import TwoDiagonals
import RimFinite

/-! Restrict the signed edge prices to three columns. A single position
is chosen for each of the five original vertices. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Diagonal
open Local

variable {P : Set E} {p : Fin 5 → E} {n : ℕ}

abbrev Index (n : ℕ) := Fin 3 × Fin n

def pos {n : ℕ} (X : Fin 3 → Fin n → E) (j : Index n) := X j.1 j.2

def score {n : ℕ} (X : Fin 3 → Fin n → E) (G : Index n → Index n → ℝ) (i j k : Index n) :=
  (G j k + G k i + G i j) / det (pos X i) (pos X j) (pos X k)

def entry {n : ℕ} (l : Fin 5 → Index n) (i : Fin 5) : Index n := l i

structure Bad (X : Fin 3 → Fin n → E) (l : Fin 5 → Index n)
    (j k : Fin 5) (G : Index n → Index n → ℝ) : Prop where
  skew : ∀ u v, G u v = -G v u
  root : ∀ i, G (entry l 0) i = 0
  pin1 : G (entry l 1) (entry l j) = 0
  pin2 : G (entry l 1) (entry l k) = 0
  boundary : G (entry l 1) (entry l 2) + G (entry l 2) (entry l 3) +
    G (entry l 3) (entry l 4) = -1
  flat : ∀ u v w, det (pos X u) (pos X v) (pos X w) = 0 → G u v + G v w + G w u = 0
  equal : ∀ u v, pos X u = pos X v → ∀ w, G u w = G v w
  rows : ∀ a b c : Fin 3, a ≤ b → b ≤ c → ∀ σ τ : Equiv.Perm (Fin n),
    (∀ i, det (X a i) (X b (σ i)) (X c (τ i)) ≠ 0) →
    0 ≤ ∑ i, score X G (a,i) (b,σ i) (c,τ i)

structure Cover (P : Set E) (p : Fin 5 → E) (X : Fin 3 → Fin n → E)
    (l : Fin 5 → Index n) : Prop where
  vertex : ∀ i, pos X (l i) = p i
  valid : ∀ j, X j ∈ Dual.slice n P (n • centroid P)

theorem forced (hp : IsPentagon P) (h : Rim.ordered P p) [NeZero n] (hf : ¬ Published P n)
    {j k : Fin 5} (hl : Rim.legal P p j k) {X : Fin 3 → Fin n → E} {l : Fin 5 → Index n}
    (hx : Cover P p X l) : ∃ G, Bad X l j k G := by
  have he := hx.vertex
  have hn : ¬ Mix P n := fun hm => hf ((published_iff hp n).mpr hm)
  obtain ⟨F,hF,hp',hv,hb⟩ := force_at hp h hn hl.1 hl.2.1 hl.2.2
  refine ⟨fun u v => F (pos X u) (pos X v),fun _ _ => hF.1 _ _,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp only [entry,he]
    exact hp'.2.1 _
  · simp only [entry,he]
    exact hp'.2.2.1
  · simp only [entry,he]
    exact hp'.2.2.2
  · simp only [entry,he]
    unfold boundary at hb
    linarith only [hb,hp'.2.1 (p 1),hp'.2.1 (p 4),hF.1 (p 0) (p 4)]
  · intro u v w ht
    linarith only [hF.flat ht]
  · intro u v heq w
    rw [heq]
  · intro a b c _ _ σ τ hd
    have perm (q : Fin 3) (π : Equiv.Perm (Fin n)) :
        X q ∘ π ∈ Dual.slice n P (n • centroid P) :=
      ⟨fun i => (hx.valid q).1 (π i), (Equiv.sum_comp π (X q)).trans (hx.valid q).2⟩
    exact hv _ _ _ (hx.valid a) (perm b σ) (perm c τ) hd

def Pass (p : Fin 5 → E) (X : Fin 3 → Fin n → E) (l : Fin 5 → Index n) : Prop :=
  ∃ j k, Rim.pin p j k ∧ ∀ G, ¬ Bad X l j k G

theorem Cover.published (hp : IsPentagon P) (h : Rim.ordered P p) [NeZero n]
    {X : Fin 3 → Fin n → E} {l : Fin 5 → Index n} (hx : Cover P p X l)
    (ht : Pass p X l) : Published P n := by
  obtain ⟨j,k,hl,hg⟩ := ht
  by_contra hf
  obtain ⟨G,hG⟩ := forced hp h hf ((Rim.pin_iff hp h j k).mp hl) hx
  exact hg G hG

theorem sizes :
    Fintype.card (Index 3) = 9 ∧ Fintype.card (Index 4) = 12 ∧
    Fintype.card (Index 5) = 15 := by
  simp [Index]

end PentMix.Table.Diagonal
