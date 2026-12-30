import RimPair

/-! One anchored column per vertex, with every entry on the boundary. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Rim

variable {P : Set E} {q : E} {n : ℕ}

lemma reduced_target (hp : IsPentagon P) (hq : q ∈ P) {z : E} (hz : z ∈ P) (hn : 1 ≤ n) :
    ((1-1/(n:ℝ)) • q + (1/(n:ℝ)) • z) ∈ P ∧
    n • ((1-1/(n:ℝ)) • q + (1/(n:ℝ)) • z) + q = n • q + z := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  constructor
  · exact hp.2.1 hq hz (sub_nonneg.mpr ((div_le_one hn₀).mpr hn')) (by positivity) (by ring)
  · ext l
    simp only [← Nat.cast_smul_eq_nsmul ℝ,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    field_simp [hn₀.ne']
    ring

lemma prepend {p : Fin n → E} (h : ∀ i, p i ∈ frontier P) (hq : q ∈ frontier P)
    {v : E} (hs : ∑ i, p i = v) :
    (∀ i, (Fin.cons q p : Fin (n+1) → E) i ∈ frontier P) ∧
      ∑ i, (Fin.cons q p : Fin (n+1) → E) i = q+v := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hq
    · simpa only [Fin.cons_succ] using h j
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hs]

theorem boundary_average (hp : IsPentagon P) (hn : 2 ≤ n) (hq : q ∈ P) :
    ∃ p : Fin n → E, (∀ i, p i ∈ frontier P) ∧ ∑ i, p i = n • q := by
  induction n,hn using Nat.le_induction generalizing q with
  | base =>
    obtain ⟨x,hx,y,hy,he⟩ := boundary_pair hp.1 hp.2.1 hq
    refine ⟨![x,y],?_,?_⟩
    · intro i
      fin_cases i <;> assumption
    · simpa only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,two_smul] using he
  | succ n hn ih =>
    obtain ⟨x,hx,z,hz,he⟩ := boundary_pair hp.1 hp.2.1 hq
    have hzp : z ∈ P := by
      rw [← hp.1.isClosed.closure_eq]
      exact hz.1
    obtain ⟨ht,ht'⟩ := reduced_target hp hq hzp (by omega : 1 ≤ n)
    obtain ⟨p,hp',hm⟩ := ih ht
    obtain ⟨hall,hsum⟩ := prepend hp' hx hm
    refine ⟨_,hall,hsum.trans ?_⟩
    rw [add_smul,one_smul]
    rw [show _ = n • q + z - q from eq_sub_of_add_eq ht']
    rw [show z=q+q-x by rw [← he,add_sub_cancel_left]]
    abel

lemma residual (hp : IsPentagon P) (hq : q ∈ P) (hn : 2 ≤ n) :
    ∃ z ∈ P, q + n • z = (n+1) • centroid P := by
  let g := centroid P
  let m := (1/2:ℝ) • ((3:ℕ) • g - q)
  have h₁ : m ∈ P := Chord.mate hp hq
  have h₂ : g ∈ P := Pair.centroid_mem hp
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  refine ⟨_,hp.2.1 h₁ h₂ (by positivity : (0:ℝ) ≤ 2/n)
    (sub_nonneg.mpr ((div_le_one hn₀).mpr hn')) (by ring),?_⟩
  ext l
  simp only [m,g,← Nat.cast_smul_eq_nsmul ℝ,PiLp.add_apply,PiLp.smul_apply,
    PiLp.sub_apply,smul_eq_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  field_simp [hn₀.ne']
  ring

theorem anchored (hp : IsPentagon P) (hq : q ∈ P) (hn : 3 ≤ n) :
    ∃ p : Fin n → E, (∃ i, p i = q) ∧ (∀ i, p i = q ∨ p i ∈ frontier P) ∧
      p ∈ Dual.slice n P (n • centroid P) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨z,hz,he⟩ := residual hp hq (by omega : 2 ≤ n)
    obtain ⟨p,hp',hs⟩ := boundary_average hp (by omega : 2 ≤ n) hz
    refine ⟨Fin.cons q p,⟨0,rfl⟩,?_,?_,?_⟩
    · intro i
      refine Fin.cases (.inl rfl) (fun j => .inr ?_) i
      simpa only [Fin.cons_succ] using hp' j
    · intro i
      refine Fin.cases hq (fun j => ?_) i
      rw [Fin.cons_succ,← hp.1.isClosed.closure_eq]
      exact (hp' j).1
    · rw [Fin.sum_univ_succ]
      simpa only [Fin.cons_zero,Fin.cons_succ,hs] using he

end PentMix.Table.Rim
