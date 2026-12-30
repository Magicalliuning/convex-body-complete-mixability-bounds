import OrbitLaw
import SideRows

/-! A sufficient test on one shape. The finite interpolation values are
free at the right endpoints up to the four linear motion identities. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Vary

variable {p : Corners} {n : ℕ} {F : C(E,ℝ)} {d : ℝ}

def payment (p : Corners) (M : End2) (H D : SideData) := ∑ i,
  (sideCoeff M (p i) (p (Rim.turn i)) (p i) * H i 1 +
    sideCoeff M (p i) (p (Rim.turn i)) (p (Rim.turn i)) * (D i 1-H i 1))

def originZero (H D : SideData) := ∀ i, H i 0 = 0 ∧ D i 0 = 0

lemma origin_zero (F : C(E,ℝ)) (p : Corners) : originZero (heights F p) (slopes F p) := by
  intro i
  simp [heights,slopes,height,slope]

lemma payment_eq (F : C(E,ℝ)) (p : Corners) (M : End2) :
    payment p M (heights F p) (slopes F p) = speed F p (atList p M) := by
  rw [linear_density]
  apply Finset.sum_congr rfl
  intro i _
  simp [heights,slopes,height,slope,lineTri,along_zero,along_one]

lemma price_side_pos (ho : ordered p) (hn : 0 < n) (hd : 0 < d) (hf : Margin n F d)
    (w : SideRows p n) : 0 < w.eval (heights F p) (slopes F p) := by
  have ha := area_pos_of_ordered ho
  rw [area_fan] at ha
  have hs := pos_of_mul_pos_right ha (valid_body ho).2.twice_pos.le
  exact lt_of_lt_of_le (mul_pos hs (mul_pos (Nat.cast_pos.mpr hn) hd)) (hf.side_rows w)

def FixedSideTest (n : ℕ) (p : Corners) : Prop :=
  ∃ (m : ℕ) (rows : Fin m → SideRows p n),
    ∀ H D, originZero H D → (∀ M, payment p M H D = 0) → ∃ k, (rows k).eval H D ≤ 0

theorem fixed_of_weights {m : ℕ} (rows : Fin m → SideRows p n) (a : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hp : ∃ i, 0 < a i) (M : End2)
    (hc : ∀ H D, originZero H D → ∑ i, a i * (rows i).eval H D = payment p M H D) :
    FixedSideTest n p := by
  refine ⟨m,rows,fun H D hv hm => ?_⟩
  by_contra! he
  obtain ⟨k,hk⟩ := hp
  have h : 0 < ∑ i, a i * (rows i).eval H D :=
    Finset.sum_pos' (fun i _ => mul_nonneg (ha i) (he i).le)
      ⟨k,Finset.mem_univ _,mul_pos hk (he k)⟩
  rw [hc H D hv,hm M] at h
  exact lt_irrefl _ h

theorem FixedSideTest.published [NeZero n] (h : FixedSideTest n p) (ho : ordered p)
    (hz : center p = 0) : Published (polygon p) n := by
  by_contra hbad
  obtain ⟨F,d,hF⟩ := orbit_failure ho hz hbad
  obtain ⟨m,rows,hw⟩ := h
  have hm (M : End2) : payment p M (heights F p) (slopes F p) = 0 := by
    rw [payment_eq,hF.fixed]
  obtain ⟨k,hk⟩ := hw _ _ (origin_zero F p) hm
  exact (price_side_pos ho (NeZero.pos n) hF.positive hF.margin (rows k)).not_ge hk

end PentMix.Table.Vary
