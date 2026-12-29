import FiniteCuts

namespace PentMix.Table.Local

/-- For a single independent pair of pivots, one infeasible finite
system already suffices. This condition involves no unknown measure. -/
def Pass (p : Verts) (n : ℕ) :=
  ∃ j k : Fin 5, det (p 0) (p 1) (p j) ≠ 0 ∧ det (p 0) (p 1) (p k) ≠ 0 ∧
    det (meanData p) (pivot (meanData p) (p 0) (p 1) (p j))
      (pivot (meanData p) (p 0) (p 1) (p k)) ≠ 0 ∧
    ∃ C : Fin 4 → Fin n → E, permitted p C ∧ ∀ A, ¬ Rejection p C j k A

theorem Pass.mix {p : Verts} {n : ℕ} [NeZero n] (h : Pass p n) (hp : positive p) :
    Mix (region p) n := by
  obtain ⟨j,k,hj,hk,ht,C,hc,ha⟩ := h
  rw [meanData_eq hp] at ht
  by_contra hn
  obtain ⟨G,hg,hi,hv,hb⟩ := force_at hp.isPentagon hp.cycle hn hj hk ht
  obtain ⟨A,hA⟩ := restrict_four hp (j:=j) (k:=k) hg hi hv hb C hc
  exact ha A hA

theorem Pass.every {p : Verts} (hp : positive p) (h₃ : Pass p 3) (h₄ : Pass p 4)
    (h₅ : Pass p 5) (n : ℕ) (hn : 3 ≤ n) : Published (region p) n :=
  (published_iff hp.isPentagon n).mpr ((mix_all_iff _).mpr ⟨h₃.mix hp,h₄.mix hp,h₅.mix hp⟩ n hn)

theorem failure_at_same_body {P : Set E} (hp : IsPentagon P) :
    (∃ n, 3 ≤ n ∧ ¬ Published P n) →
      ∃ p : Verts, region p = P ∧ positive p ∧
      ∃ n, 3 ≤ n ∧ n ≤ 5 ∧ Fintype.card (Idx n) ≤ 25 ∧
        (n = 4 → ¬ Level.HasCuts P) ∧ (n = 5 → UncoveredFive P) ∧
        Obstruction p n ∧ ¬ Pass p n ∧ ¬ Published P n := by
  intro h
  obtain ⟨n,hn,hm,hb⟩ := (bad_count P hp).mp h
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨a,b,c,d,e,hc⟩ := exists_cycle hp
  let p : Verts := ![a,b,c,d,e]
  have hpos : positive p := ⟨hc.abc,hc.abd,hc.abe,hc.acd,hc.ace,hc.ade,
    hc.bcd,hc.bce,hc.bde,hc.cde⟩
  have he : region p = P := by
    change convexHull ℝ {a,b,c,d,e} = P
    rw [← hc.vertices,hp.hull]
  have hx : ¬ Mix (region p) n := by rwa [he]
  refine ⟨p,he,hpos,n,hn,hm,letters_le n hm,?_,?_,four_words hpos hx,
    fun ht => hx (ht.mix hpos),fun hj => hb ((published_iff hp n).mp hj)⟩
  · rintro rfl hu
    exact hb ((published_iff hp 4).mp hu.published)
  rintro rfl
  intro u v w y z hk
  exact ⟨fun hq => hb (Five.Centered.five ⟨hk,hq⟩ hp),
    fun hq => hb ((published_iff hp 5).mp (feasible_five hp hk hq))⟩

/-- A uniform sufficient condition of fixed size, independent of a precision index. -/
theorem via_four_words
    (h : ∀ p : Verts, positive p → Pass p 3 ∧ Pass p 4 ∧ Pass p 5) : AllPentagons := by
  rw [all_iff]
  intro P hp n hn
  apply (published_iff hp n).mp
  by_contra hb
  obtain ⟨p,_,hpos,k,hk,hm,_,_,_,_,hf,_⟩ :=
    failure_at_same_body hp ⟨n,hn,hb⟩
  obtain ⟨h3,h4,h5⟩ := h p hpos
  rcases (show k=3 ∨ k=4 ∨ k=5 by omega) with rfl|rfl|rfl
  · exact hf h3
  · exact hf h4
  exact hf h5

end PentMix.Table.Local
