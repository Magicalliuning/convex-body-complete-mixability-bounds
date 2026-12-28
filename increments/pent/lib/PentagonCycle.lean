import PentagonVertices

/-! A positively ordered cycle of the five extreme points. -/
noncomputable section
open Set
namespace PentMix.Table
variable {P : Set E} {a b c d e : E}

/-- All 10 ordered minors are strictly positive. -/
structure Cycle (P : Set E) (a b c d e : E) : Prop where
  vertices : P.extremePoints ℝ = {a,b,c,d,e}
  abc : 0 < det a b c
  abd : 0 < det a b d
  abe : 0 < det a b e
  acd : 0 < det a c d
  ace : 0 < det a c e
  ade : 0 < det a d e
  bcd : 0 < det b c d
  bce : 0 < det b c e
  bde : 0 < det b d e
  cde : 0 < det c d e

theorem exists_cycle_at (hp : IsPentagon P) (ha : a ∈ P.extremePoints ℝ) :
    ∃ b c d e, Cycle P a b c d e := by
  classical
  let V := P.extremePoints ℝ \ {a}
  have hV : V.ncard = 4 := by rw [ncard_sdiff_singleton_of_mem ha,hp.2.2.2]
  let _ : Fintype V := (finite_of_ncard_ne_zero (by rw [hV]; decide)).fintype
  let R := fun b c : V => 0 < det a b c
  have hx (v : V) : v.val ∈ P.extremePoints ℝ := v.property.1
  have hy (v : V) : a ≠ v.val := Ne.symm v.property.2
  let _ : IsStrictTotalOrder V R := {
    irrefl := fun b h => by simp [R,det] at h
    trans := fun b c d h k =>
      (corner_trans hp.2.1 ha (hx b) (hx c) (hx d) h k).1
    trichotomous := by
      intro b c h1 h2
      by_contra he
      rcases lt_or_gt_of_ne (vertex_det_ne hp.2.1 ha (hx b) (hx c) (hy b) (hy c)
        (fun h => he (Subtype.ext h))) with h | h
      · exact h2 (show 0 < det a c b by rw [det_last_swap]; exact neg_pos.mpr h)
      · exact h1 h }
  let _ : LinearOrder V := linearOrderOfSTO R
  have hn : (Finset.univ : Finset V).card = 4 := by
    rw [Finset.card_univ, ← V.toFinset_card, ← V.ncard_eq_toFinset_card', hV]
  let v := Finset.univ.orderEmbOfFin hn
  have ho (i j : Fin 4) (h : i < j) : 0 < det a (v i) (v j) := v.strictMono h
  refine ⟨v 0, v 1, v 2, v 3, ?_, ho _ _ (by decide), ho _ _ (by decide),
    ho _ _ (by decide), ho _ _ (by decide), ho _ _ (by decide), ho _ _ (by decide),
    ?_,?_,?_,?_⟩
  · have hs : Function.Surjective v :=
      ((Fintype.bijective_iff_injective_and_card v).mpr
        ⟨v.injective, by rw [Fintype.card_fin,← Finset.card_univ,hn]⟩).2
    ext x
    constructor
    · intro hx'
      by_cases he : x = a
      · exact mem_insert_iff.mpr (.inl he)
      obtain ⟨i,hi⟩ := hs ⟨x,hx',he⟩
      have hg : (v i).val = x := congrArg Subtype.val hi
      rw [← hg]
      fin_cases i <;> simp
    · simp only [mem_insert_iff,mem_singleton_iff]
      rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ha
      · exact hx _
      · exact hx _
      · exact hx _
      · exact hx _
  · exact (corner_trans hp.2.1 ha (hx _) (hx _) (hx _)
      (ho 0 1 (by decide)) (ho 1 2 (by decide))).2
  · exact (corner_trans hp.2.1 ha (hx _) (hx _) (hx _)
      (ho 0 1 (by decide)) (ho 1 3 (by decide))).2
  · exact (corner_trans hp.2.1 ha (hx _) (hx _) (hx _)
      (ho 0 2 (by decide)) (ho 2 3 (by decide))).2
  · exact (corner_trans hp.2.1 ha (hx _) (hx _) (hx _)
      (ho 1 2 (by decide)) (ho 2 3 (by decide))).2

theorem exists_cycle (hp : IsPentagon P) : ∃ a b c d e, Cycle P a b c d e := by
  have hf : (P.extremePoints ℝ).Finite := finite_of_ncard_ne_zero (by rw [hp.2.2.2]; decide)
  obtain ⟨a,ha⟩ := (Set.ncard_pos hf).mp (show 0 < (P.extremePoints ℝ).ncard by rw [hp.2.2.2]; decide)
  exact ⟨a, exists_cycle_at hp ha⟩

end PentMix.Table
