import EdgeEquivalent
import StrictTables
import SideRows

/-! Pure side tests for all short counts. A positive combination that
annihilates the data at all internal knots suffices at the tested shape
in the extremal reduction. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Vary

variable {p : Corners} {n : ℕ} {F : C(E,ℝ)} {d : ℝ}

def PositiveSides (n : ℕ) (p : Corners) : Prop :=
  ∃ (H D : SideData) (c : ℝ), pinned H D ∧ 0 < c ∧ ∀ w : SideRows p n, c ≤ w.eval H D

theorem StrictPrice.side_data (h : StrictPrice n F p d) (hn : 0 < n) : PositiveSides n p := by
  have hc := (valid_body h.order).2
  have hs : 0 < volume.real S := by
    have ha := area_pos_of_ordered h.order
    rw [area_fan] at ha
    exact pos_of_mul_pos_right ha hc.twice_pos.le
  exact ⟨_,_,_,h.edges.pinned,mul_pos hs (mul_pos (Nat.cast_pos.mpr hn) h.pos),h.margin.side_rows⟩

/-- There are finitely many rows and each row reads just three knot values
and at most one slope in each of its n slots. -/
def SideTest (n : ℕ) (p : Corners) : Prop :=
  ∃ (m : ℕ) (rows : Fin m → SideRows p n), ∀ H D, pinned H D → ∃ k, (rows k).eval H D ≤ 0

theorem side_test_of_weights {m : ℕ} (rows : Fin m → SideRows p n) (a : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hp : ∃ i, 0 < a i)
    (hc : ∀ H D, pinned H D → ∑ i, a i * (rows i).eval H D = 0) :
    SideTest n p := by
  refine ⟨m,rows,fun H D hv => ?_⟩
  by_contra! he
  obtain ⟨k,hk⟩ := hp
  have h : 0 < ∑ i, a i * (rows i).eval H D :=
    Finset.sum_pos' (fun i _ => mul_nonneg (ha i) (he i).le)
      ⟨k,Finset.mem_univ _,mul_pos hk (he k)⟩
  exact h.ne (hc H D hv).symm

lemma PositiveSides.excludes (h : PositiveSides n p) : ¬ SideTest n p := by
  obtain ⟨H,D,c,hp,hc,he⟩ := h
  rintro ⟨m,rows,h⟩
  obtain ⟨k,hk⟩ := h H D hp
  exact hc.not_ge ((he (rows k)).trans hk)

theorem strict_failure_iff (hn : 3 ≤ n) :
    (∃ P, IsPentagon P ∧ ¬ Published P n) ↔
      ∃ p, ordered p ∧ center p = 0 ∧ ¬ EdgeMixture n p ∧ PositiveSides n p := by
  constructor
  · intro h
    obtain ⟨p,F,d,hp⟩ := (price_iff hn).mp h
    exact ⟨p,hp.order,hp.zero,hp.no_mixture (by omega),hp.side_data (by omega)⟩
  rintro ⟨p,ho,hz,hneg,_⟩
  have hp := (valid_body ho).1
  exact ⟨polygon p,hp,fun h => hneg (EdgeMixture.of_mix ho hz ((published_iff hp _).mp h))⟩

theorem solve_of_sides (hn : 3 ≤ n)
    (ht : ∀ p, ordered p → center p = 0 → SideTest n p ∨ EdgeMixture n p) :
    ∀ P, IsPentagon P → Published P n := by
  intro P hp
  by_contra h
  obtain ⟨p,ho,hz,hm,hs⟩ := (strict_failure_iff hn).mp ⟨P,hp,h⟩
  exact (ht p ho hz).elim hs.excludes hm

theorem solve_all_of_sides
    (ht : ∀ n : ℕ, 3 ≤ n → n ≤ 5 → ∀ p,
      ordered p → center p = 0 → SideTest n p ∨ EdgeMixture n p ∨ Reject n p) : AllPentagons := by
  by_contra h
  obtain ⟨n,hn,hm,F,p,hp⟩ := strict_iff.mp h
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨q,G,d,hq⟩ := strict_price hn (valid_body hp.order).1 hp.returns.2.2
  rcases ht n hn hm q hq.order hq.zero with hs | he | hf
  · exact (hq.side_data (by omega)).excludes hs
  · exact hq.no_mixture (by omega) he
  · exact hq.toObstruction.no_rejection hf

end PentMix.Table.Vary
