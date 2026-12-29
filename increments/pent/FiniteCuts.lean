import Force
import OpenFamily

/- Any four columns together with the original five vertices. Extra
columns over the resulting alphabet are also allowed in the test. -/
noncomputable section
open Set
namespace PentMix.Table.Local

abbrev Idx (n : ℕ) := Fin 5 ⊕ (Fin 4 × Fin n)

def letter {n : ℕ} (p : Verts) (C : Fin 4 → Fin n → E) : Idx n → E
  | .inl i => p i
  | .inr (j,i) => C j i

def meanData (p : Verts) :=
  (1/3:ℝ) • (p 0 + fanLeft (p 0) (p 1) (p 2) (p 3) (p 4) +
    fanRight (p 0) (p 1) (p 2) (p 3) (p 4))

lemma meanData_eq {p : Verts} (hp : positive p) : meanData p = centroid (region p) := by
  rw [meanData,hp.cycle.fan_sum hp.isPentagon,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num
  rfl

def triangle (a b c x : E) :=
  0 ≤ det b c x ∧ 0 ≤ det c a x ∧ 0 ≤ det a b x

def inside (p : Verts) (x : E) :=
  triangle (p 0) (p 1) (p 2) x ∨ triangle (p 0) (p 2) (p 3) x ∨ triangle (p 0) (p 3) (p 4) x

lemma inside.mem {p : Verts} {x : E} (hi : inside p x) (hp : positive p) : x ∈ region p := by
  have h (a b c : E) (ha : a ∈ region p) (hb : b ∈ region p) (hc : c ∈ region p)
      (ho : 0 < det a b c) (ht : triangle a b c x) : x ∈ region p := by
    obtain ⟨t,hu,he⟩ := (cell_pos ho).mpr ht
    exact he ▸ pt_mem hp.isPentagon.2.1 ha hb hc hu
  rcases hi with ht|ht|ht
  · exact h _ _ _ hp.cycle.mem hp.cycle.next.mem hp.cycle.next.next.mem hp.abc ht
  · exact h _ _ _ hp.cycle.mem hp.cycle.next.next.mem hp.cycle.next.next.next.mem hp.acd ht
  exact h _ _ _ hp.cycle.mem hp.cycle.next.next.next.mem hp.cycle.next.next.next.next.mem hp.ade ht

def permitted (p : Verts) {n : ℕ} (C : Fin 4 → Fin n → E) :=
  ∀ j, (∀ i, inside p (C j i)) ∧ (∑ i, C j i) = n • meanData p

def score {n : ℕ} (V : Idx n → E) (A : Idx n → Idx n → ℝ) (i j k : Idx n) :=
  (A i j + A j k + A k i) / det (V i) (V j) (V k)

def vertex {n : ℕ} (i : Fin 5) : Idx n := .inl i

/-- Inequalities over a finite index set after fixing the four words.
The choice of the two zero entries is independent of those words. -/
structure Rejection (p : Verts) {n : ℕ} (C : Fin 4 → Fin n → E)
    (j k : Fin 5) (A : Idx n → Idx n → ℝ) : Prop where
  skew : ∀ i h, A i h = -A h i
  root : ∀ i, A (vertex 0) i = 0
  pin1 : A (vertex 1) (vertex j) = 0
  pin2 : A (vertex 1) (vertex k) = 0
  boundary : A (vertex 1) (vertex 2) + A (vertex 2) (vertex 3) + A (vertex 3) (vertex 4) = -1
  flat : ∀ i h l, det (letter p C i) (letter p C h) (letter p C l) = 0 →
    A i h + A h l + A l i = 0
  test : ∀ X Y Z : Fin n → Idx n,
    (∑ t, letter p C (X t)) = n • meanData p →
    (∑ t, letter p C (Y t)) = n • meanData p →
    (∑ t, letter p C (Z t)) = n • meanData p →
    (∀ t, det (letter p C (X t)) (letter p C (Y t)) (letter p C (Z t)) ≠ 0) →
    0 ≤ ∑ t, score (letter p C) A (X t) (Y t) (Z t)

variable {p : Verts} {n : ℕ} {C : Fin 4 → Fin n → E}

lemma letter_mem (hp : positive p) (h : permitted p C) (i : Idx n) :
    letter p C i ∈ region p := by
  rcases i with i|⟨j,i⟩
  · fin_cases i
    · exact hp.cycle.mem
    · exact hp.cycle.next.mem
    · exact hp.cycle.next.next.mem
    · exact hp.cycle.next.next.next.mem
    · exact hp.cycle.next.next.next.next.mem
  exact ((h j).1 i).mem hp

def Rejects (p : Verts) (n : ℕ) (j k : Fin 5) :=
  ∀ C : Fin 4 → Fin n → E, permitted p C → ∃ A, Rejection p C j k A

lemma restrict_four (hp : positive p) {G : E → E → ℝ} {j k : Fin 5}
    (hg : PathLaw G) (hi : pinned (p 0) (p 1) (p j) (p 1) (p k) G)
    (hv : Valid (region p) n G) (hb : boundary G (p 0) (p 1) (p 2) (p 3) (p 4) = -1) :
    Rejects p n j k := by
  intro C h
  let V := letter p C
  refine ⟨fun i j => G (V i) (V j),fun i j => hg.1 _ _,fun i => hi.2.1 _,
    hi.2.2.1,hi.2.2.2,?_,?_,?_⟩
  · change G (p 1) (p 2) + G (p 2) (p 3) + G (p 3) (p 4) = -1
    unfold boundary at hb
    linarith only [hb,hi.2.1 (p 1),hi.2.1 (p 4),hg.1 (p 0) (p 4)]
  · intro i j k he
    linarith only [hg.flat he]
  intro X Y Z hX hY hZ hd
  rw [meanData_eq hp] at hX hY hZ
  have hmem := letter_mem hp h
  have ht := hv (V ∘ X) (V ∘ Y) (V ∘ Z)
    ⟨fun i => hmem _,hX⟩ ⟨fun i => hmem _,hY⟩ ⟨fun i => hmem _,hZ⟩ hd
  convert ht using 1
  apply Finset.sum_congr rfl
  intro i _
  change (G (V (X i)) (V (Y i))+G (V (Y i)) (V (Z i))+G (V (Z i)) (V (X i))) /
    det (V (X i)) (V (Y i)) (V (Z i)) = ratio G (V (X i)) (V (Y i)) (V (Z i))
  unfold ratio; ring

def Obstruction (p : Verts) (n : ℕ) :=
  Rejects p n 2 3 ∨ Rejects p n 2 4 ∨ Rejects p n 3 4

theorem four_words [NeZero n] (hp : positive p) (hn : ¬ Mix (region p) n) :
    Obstruction p n := by
  have hc := hp.cycle
  rcases choices hc (centroid (region p)) with q|q|q
  · obtain ⟨_,h₀,h₁,h₂,h₃⟩ := force_at hp.isPentagon hc hn hc.abc.ne' hc.abd.ne' q
    exact Or.inl (restrict_four hp h₀ h₁ h₂ h₃)
  · obtain ⟨_,h₀,h₁,h₂,h₃⟩ := force_at hp.isPentagon hc hn hc.abc.ne' hc.abe.ne' q
    exact Or.inr (Or.inl (restrict_four hp h₀ h₁ h₂ h₃))
  obtain ⟨_,h₀,h₁,h₂,h₃⟩ := force_at hp.isPentagon hc hn hc.abd.ne' hc.abe.ne' q
  exact Or.inr (Or.inr (restrict_four hp h₀ h₁ h₂ h₃))

theorem letters_le (n : ℕ) (hn : n ≤ 5) : Fintype.card (Idx n) ≤ 25 := by
  simp only [Idx,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod]
  omega

theorem suffice [NeZero n] (hp : positive p)
    (h : ∃ C : Fin 4 → Fin n → E, permitted p C ∧
      ∀ A j k, (j=2 ∧ k=3 ∨ j=2 ∧ k=4 ∨ j=3 ∧ k=4) → ¬ Rejection p C j k A) :
    Published (region p) n := by
  apply (published_iff hp.isPentagon _).mpr
  obtain ⟨C,hc,hu⟩ := h
  by_contra hn
  rcases four_words hp hn with ha|hb|hd
  · obtain ⟨A,hA⟩ := ha C hc
    exact hu A 2 3 (Or.inl ⟨rfl,rfl⟩) hA
  · obtain ⟨A,hA⟩ := hb C hc
    exact hu A 2 4 (Or.inr (Or.inl ⟨rfl,rfl⟩)) hA
  obtain ⟨A,hA⟩ := hd C hc
  exact hu A 3 4 (Or.inr (Or.inr ⟨rfl,rfl⟩)) hA

end PentMix.Table.Local
