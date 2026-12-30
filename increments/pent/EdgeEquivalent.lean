import EdgeMixture
import QuadBridge

/-! Any failure at a fixed count has a strict price obstruction on a
centered pentagon, even allowing area to be exchanged for side laws. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Vary

variable {p : Corners} {n : ℕ} {F : C(E,ℝ)} {d : ℝ} {P : Set E}

structure StrictPrice (n : ℕ) (F : C(E,ℝ)) (p : Corners) (d : ℝ) : Prop extends Obstruction n F p where
  least : LeastScore F p
  pos : 0 < d
  margin : Margin n F d

theorem strict_price (hn : 3 ≤ n) (hp : IsPentagon P) (hbad : ¬ Published P n) :
    ∃ p F d, StrictPrice n F p d := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨p,F,d,h,h₀,h₁,h₂⟩ := strong_minimum hp hbad
  exact ⟨p,F,d,h.obstruction hn,h₀,h₁,h₂⟩

theorem price_iff (hn : 3 ≤ n) :
    (∃ P, IsPentagon P ∧ ¬ Published P n) ↔ ∃ p F d, StrictPrice n F p d := by
  constructor
  · rintro ⟨P,hp,hbad⟩
    exact strict_price hn hp hbad
  rintro ⟨p,F,d,h⟩
  let _ : NeZero n := ⟨by omega⟩
  exact ⟨polygon p,(valid_body h.order).1,h.toObstruction.returns.2.2⟩

theorem StrictPrice.no_mixture (h : StrictPrice n F p d) (hn : 0 < n) : ¬ EdgeMixture n p :=
  fun hm => hm.excludes hn h.margin h.pos h.edges h.negative.le

theorem mixture_iff (hn : 3 ≤ n) :
    (∀ P, IsPentagon P → Published P n) ↔
      ∀ p, ordered p → center p = 0 → EdgeMixture n p := by
  constructor
  · intro hall p ho hz
    have hp := (valid_body ho).1
    exact EdgeMixture.of_mix ho hz ((published_iff hp n).mp (hall _ hp))
  intro hall P hp
  by_contra hbad
  obtain ⟨p,F,d,h⟩ := strict_price hn hp hbad
  exact h.no_mixture (by omega) (hall p h.order h.zero)

theorem mixtures_iff_all :
    AllPentagons ↔ ∀ n : ℕ, 3 ≤ n → n ≤ 5 → ∀ p, ordered p → center p = 0 → EdgeMixture n p := by
  constructor
  · intro hall n hn _
    apply (mixture_iff hn).mp
    intro P hp
    exact hall P n ⟨hp.1,hp.2.1,hp.2.2.1⟩ hp.2.2.2 hn
  intro hall
  by_contra hbad
  obtain ⟨n,hn,hm,F,p,hp⟩ := strict_iff.mp hbad
  let _ : NeZero n := ⟨by omega⟩
  exact hp.returns.2.2 ((mixture_iff hn).mpr (hall n hn hm) _ (valid_body hp.order).1)

end PentMix.Table.Vary
