import PentPrice
import PentEleven

/- A finite partition by linear inequalities. Every leaf gives contact counts,
a reserve size and an offset, checked directly over the reals. -/
noncomputable section
namespace PentMix.Table.Reserve

theorem cover_ten (u v w : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ v) (h2 : v ≤ w)
    (hs : u+v+w=1) : Covers 10 u v w := by
  rcases le_total ((-24) * u + (-24) * v + (19) * w) 0 with h3 | h3
  · rcases le_total ((4) * u + (4) * v + (-7) * w) 0 with h4 | h4
    · rcases le_total ((-8) * u + (9) * v + (-8) * w) 0 with h5 | h5
      · rcases le_total ((-16) * u + (-16) * v + (19) * w) 0 with h6 | h6
        · rcases le_total ((-8) * u + (4) * v + (1) * w) 0 with h7 | h7
          · refine .inl ⟨2, 2, 3, 3, 5 / 6, ?_⟩
            refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
            · linarith only [h3, h4, hs]
            · refine ⟨?_, ?_, ?_, ?_⟩
              · norm_num; linarith only [h4]
              · norm_num; linarith only [h1, h7]
              · norm_num; linarith only [h7]
              · norm_num; linarith only [h3, h6]
          · refine .inl ⟨1, 2, 2, 5, 1 / 2, ?_⟩
            refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
            · linarith only [h3, h4, hs]
            · refine ⟨?_, ?_, ?_, ?_⟩
              · norm_num; linarith only [h3, h4]
              · norm_num; linarith only [h0, h6, h7]
              · norm_num; linarith only [h2, h6]
              · norm_num; linarith only [h6]
        · rcases le_total ((16) * u + (-32) * v + (7) * w) 0 with h7 | h7
          · rcases le_total ((-24) * u + (12) * v + (-5) * w) 0 with h8 | h8
            · rcases le_total ((12) * u + (-24) * v + (7) * w) 0 with h9 | h9
              · refine .inl ⟨1, 2, 3, 4, 5 / 8, ?_⟩
                refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
                · linarith only [h3, h4, hs]
                · refine ⟨?_, ?_, ?_, ?_⟩
                  · norm_num; linarith only [h3, h6]
                  · norm_num; linarith only [h9]
                  · norm_num; linarith only [h8]
                  · norm_num; linarith only [h3]
              · rcases le_total ((12) * u + (12) * v + (-13) * w) 0 with h10 | h10
                · refine .inl ⟨1, 1, 3, 5, 1 / 2, ?_⟩
                  refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
                  · linarith only [h3, h4, hs]
                  · refine ⟨?_, ?_, ?_, ?_⟩
                    · norm_num; linarith only [h10]
                    · norm_num; linarith only [h7, h9]
                    · norm_num; linarith only [h0, h3, h9]
                    · norm_num; linarith only [h3, h4]
                · refine .inr (.inl ⟨2, 3, 2, 3, 5 / 6, ?_⟩)
                  refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
                  · linarith only [h0, h3, h9, hs]
                  · refine ⟨?_, ?_, ?_, ?_⟩
                    · norm_num; linarith only [h0, h9, h10]
                    · norm_num; linarith only [h0, h1, h6]
                    · norm_num; linarith only [h0, h1, h10]
                    · norm_num; linarith only [h0, h1, h6]
            · rcases le_total ((12) * u + (12) * v + (-13) * w) 0 with h9 | h9
              · refine .inl ⟨0, 2, 3, 5, 1 / 2, ?_⟩
                refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
                · linarith only [h3, h4, hs]
                · refine ⟨?_, ?_, ?_, ?_⟩
                  · norm_num; linarith only [h9]
                  · norm_num; linarith only [h0, h3, h8]
                  · norm_num; linarith only [h0, h9]
                  · norm_num; linarith only [h3, h4]
              · rcases le_total ((-8) * u + (-3) * v + (4) * w) 0 with h10 | h10
                · refine .inr (.inr ⟨3, 1, 3, 3, 5 / 6, ?_⟩)
                  refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
                  · linarith only [h0, h1, h3, hs]
                  · refine ⟨?_, ?_, ?_, ?_⟩
                    · norm_num; linarith only [h0, h3, h8]
                    · norm_num; linarith only [h10]
                    · norm_num; linarith only [h2, h4]
                    · norm_num; linarith only [h5]
                · refine .inr (.inr ⟨3, 0, 3, 4, 5 / 8, ?_⟩)
                  refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
                  · linarith only [h0, h1, h8, hs]
                  · refine ⟨?_, ?_, ?_, ?_⟩
                    · norm_num; linarith only [h0, h9, h10]
                    · norm_num; linarith only [h2, h3]
                    · norm_num; linarith only [h0, h1, h6]
                    · norm_num; linarith only [h2, h3]
          · refine .inl ⟨1, 1, 3, 5, 1 / 2, ?_⟩
            refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
            · linarith only [h3, h4, hs]
            · refine ⟨?_, ?_, ?_, ?_⟩
              · norm_num; linarith only [h0, h1, h7]
              · norm_num; linarith only [h0, h1, h2]
              · norm_num; linarith only [h0, h3, h7]
              · norm_num; linarith only [h3, h4]
      · refine .inr (.inr ⟨3, 0, 3, 4, 5 / 8, ?_⟩)
        refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
        · linarith only [h0, h1, h5, hs]
        · refine ⟨?_, ?_, ?_, ?_⟩
          · norm_num; linarith only [h0, h1, h5]
          · norm_num; linarith only [h2, h3]
          · norm_num; linarith only [h0, h2, h5]
          · norm_num; linarith only [h2, h3]
    · refine .inl ⟨1, 2, 2, 5, 1 / 2, ?_⟩
      refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
      · linarith only [h0, h1, h2, hs]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · norm_num; linarith only [h0, h1, h2]
        · norm_num; linarith only [h1, h4]
        · norm_num; linarith only [h0, h2, h4]
        · norm_num; linarith only [h3, h4]
  · rcases le_total ((-32) * u + (16) * v + (-9) * w) 0 with h4 | h4
    · rcases le_total ((-32) * u + (-32) * v + (3) * w) 0 with h5 | h5
      · rcases le_total ((16) * u + (16) * v + (-9) * w) 0 with h6 | h6
        · rcases le_total ((16) * u + (-32) * v + (3) * w) 0 with h7 | h7
          · refine .inl ⟨0, 1, 4, 5, 1 / 2, ?_⟩
            refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
            · linarith only [h3, h5, hs]
            · refine ⟨?_, ?_, ?_, ?_⟩
              · norm_num; linarith only [h6]
              · norm_num; linarith only [h7]
              · norm_num; linarith only [h4]
              · norm_num; linarith only [h5]
          · rcases le_total ((4) * u + (4) * v + (-1) * w) 0 with h8 | h8
            · refine .inl ⟨0, 0, 5, 5, 1 / 2, ?_⟩
              refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
              · linarith only [h3, h5, hs]
              · refine ⟨?_, ?_, ?_, ?_⟩
                · norm_num; linarith only [h8]
                · norm_num; linarith only [h0, h1, h2]
                · norm_num; linarith only [h0, h8]
                · norm_num; linarith only [h3, h5]
            · refine .inl ⟨0, 1, 6, 3, 5 / 6, ?_⟩
              refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
              · linarith only [h3, h5, hs]
              · refine ⟨?_, ?_, ?_, ?_⟩
                · norm_num; linarith only [h1, h7]
                · norm_num; linarith only [h1, h8]
                · norm_num; linarith only [h0, h1, h7]
                · norm_num; linarith only [h3, h5]
        · rcases le_total ((-24) * u + (12) * v + (-1) * w) 0 with h7 | h7
          · refine .inl ⟨1, 1, 3, 5, 1 / 2, ?_⟩
            refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
            · linarith only [h3, h5, hs]
            · refine ⟨?_, ?_, ?_, ?_⟩
              · norm_num; linarith only [h3, h5]
              · norm_num; linarith only [h1, h7]
              · norm_num; linarith only [h7]
              · norm_num; linarith only [h3, h6]
          · rcases le_total ((12) * u + (-24) * v + (11) * w) 0 with h8 | h8
            · refine .inl ⟨0, 2, 3, 5, 1 / 2, ?_⟩
              refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
              · linarith only [h3, h5, hs]
              · refine ⟨?_, ?_, ?_, ?_⟩
                · norm_num; linarith only [h3, h5]
                · norm_num; linarith only [h8]
                · norm_num; linarith only [h4, h7]
                · norm_num; linarith only [h0, h8]
            · rcases le_total ((20) * u + (20) * v + (-13) * w) 0 with h9 | h9
              · refine .inl ⟨0, 2, 5, 3, 5 / 6, ?_⟩
                refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
                · linarith only [h3, h5, hs]
                · refine ⟨?_, ?_, ?_, ?_⟩
                  · norm_num; linarith only [h9]
                  · norm_num; linarith only [h0, h6, h7]
                  · norm_num; linarith only [h0, h9]
                  · norm_num; linarith only [h3, h6]
              · refine .inl ⟨1, 2, 4, 3, 5 / 6, ?_⟩
                refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
                · linarith only [h3, h5, hs]
                · refine ⟨?_, ?_, ?_, ?_⟩
                  · norm_num; linarith only [h3, h5]
                  · norm_num; linarith only [h0, h6, h7]
                  · norm_num; linarith only [h0, h8, h9]
                  · norm_num; linarith only [h3, h9]
      · refine .inl ⟨0, 0, 5, 5, 1 / 2, ?_⟩
        refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
        · linarith only [h0, h1, h3, hs]
        · refine ⟨?_, ?_, ?_, ?_⟩
          · norm_num; linarith only [h3, h5]
          · norm_num; linarith only [h0, h1, h2]
          · norm_num; linarith only [h0, h1, h5]
          · norm_num; linarith only [h0, h1, h2]
    · refine .inl ⟨0, 2, 3, 5, 1 / 2, ?_⟩
      refine ⟨by decide, by decide, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
      · linarith only [h0, h1, h2, hs]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · norm_num; linarith only [h0, h1, h3]
        · norm_num; linarith only [h0, h1, h4]
        · norm_num; linarith only [h0, h1, h2]
        · norm_num; linarith only [h0, h1, h4]

open OMA.S_finance_convex_body_complete_mixability in
theorem ten (K : Set (EuclideanSpace ℝ (Fin 2))) (hb : IsConvexBody K)
    (he : (K.extremePoints ℝ).ncard = 5) :
    CompletelyMixable 10 (OMA.S_finance_convex_body_complete_mixability.uniformOn K) :=
  weights_suffice ⟨hb.1,hb.2.1,hb.2.2,he⟩ cover_ten

open OMA.S_finance_convex_body_complete_mixability in
theorem at_least_ten (K : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ)
    (hb : IsConvexBody K) (he : (K.extremePoints ℝ).ncard = 5) (hn : 10 ≤ n) :
    CompletelyMixable n (OMA.S_finance_convex_body_complete_mixability.uniformOn K) := by
  rcases hn.eq_or_lt with h | h
  · subst n
    exact ten K hb he
  · exact eleven K n hb he h

end PentMix.Table.Reserve
