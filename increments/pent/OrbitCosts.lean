import OrbitOriginal
import TriSubdivision

/-! Finite tableau identities can include degenerate rows on a fixed
pentagon. Neither separate membership tests nor divisions by signed
triangle areas occur in the sufficient condition. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Vary

variable {P : Set E} {p : Corners} {n : ℕ} {F : C(E,ℝ)} {d : ℝ}

lemma recenter_tri (F : C(E,ℝ)) (a b c g : E) :
    tri (recenter F g) a b c = tri F (a-g) (b-g) (c-g) := by
  have he (x) : pt (a-g) (b-g) (c-g) x = pt a b c x - g := by
    ext i
    simp only [pt,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    ring
  simp only [tri,he]
  rfl

lemma recenter_rate (F : C(E,ℝ)) (a b u v g : E) :
    rate (recenter F g) a b u v = rate F (a-g) (b-g) u v := by
  simp only [rate,recenter_tri,sub_sub_sub_cancel_right]

lemma recenter_speed (p v : Corners) (F : C(E,ℝ)) :
    speed (recenter F (Rim.mean p)) p v = speed F (adjusted p) v := by
  simp only [speed_eq,recenter_rate,adjusted,shiftBy]

lemma Margin.rows (hf : Margin n F d) (A B C : Fin n → E)
    (ha : ∑ j, A j = 0) (hb : ∑ j, B j = 0) (hc : ∑ j, C j = 0) :
    volume.real S * ((n:ℝ)*d) ≤ ∑ j, tri F (A j) (B j) (C j) := by
  have hi (j : Fin n) : Integrable (fun u => F (pt (A j) (B j) (C j) u)) (volume.restrict S) :=
    (F.continuous.comp (cont_pt _ _ _)).continuousOn.integrableOn_compact compact_S
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact compact_S.measure_lt_top⟩
  unfold tri
  rw [← integral_finsetSum _ (f:=fun j u => F (pt (A j) (B j) (C j) u)) (fun j _ => hi j)]
  have hl : volume.real S * ((n:ℝ)*d) = ∫ _u in S, (n:ℝ)*d := by
    rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul]
  rw [hl]
  apply integral_mono (integrable_const _) (integrable_finsetSum _ (fun i _ => hi i))
  intro u
  apply hf
  simp only [pt,Finset.sum_add_distrib,← Finset.smul_sum,ha,hb,hc,smul_zero,add_zero]

structure Cost (n : ℕ) (p : Corners) (F : C(E,ℝ)) : Prop where
  negative : score F p < 0
  velocity : ∀ M : End2, speed F p (atList (adjusted p) M) = 0
  rows : ∀ A B C : Fin n → E,
    ∑ j, A j = n • Rim.mean p → ∑ j, B j = n • Rim.mean p →
    ∑ j, C j = n • Rim.mean p → 0 < ∑ j, tri F (A j) (B j) (C j)

theorem price_on_input [NeZero n] (hp : IsPentagon P) (h : Rim.ordered P p)
    (hf : ¬ Published P n) : ∃ F, Cost n p F := by
  have ho := order_of_cycle h
  obtain ⟨G,d,hG⟩ := orbit_failure (adjusted_order ho) (adjusted_zero ho)
    (mt (adjusted_iff hp h).mpr hf)
  refine ⟨recenter G (Rim.mean p),?_,?_,?_⟩
  · simpa only [score,adjusted,shiftBy,piece_shift] using hG.negative
  · intro M
    rw [recenter_speed,hG.fixed]
  intro A B C ha hb hc
  have hv := area_pos_of_ordered ho
  rw [area_fan] at hv
  have hs := pos_of_mul_pos_right hv h.twice_pos.le
  have hpos := mul_pos hs (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hG.positive)
  simp only [recenter_tri]
  exact lt_of_lt_of_le hpos (hG.margin.rows
    (fun j => A j-Rim.mean p) (fun j => B j-Rim.mean p) (fun j => C j-Rim.mean p)
    (by rw [shift_sum,ha,sub_self]) (by rw [shift_sum,hb,sub_self])
    (by rw [shift_sum,hc,sub_self]))

theorem tableau [NeZero n] (hp : IsPentagon P) (h : Rim.ordered P p)
    {ι : Type} [Fintype ι] (A B C : ι → Fin n → E) (weight : ι → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hk : ∃ i, 0 < weight i)
    (ha : ∀ i, ∑ j, A i j = n • Rim.mean p)
    (hb : ∀ i, ∑ j, B i j = n • Rim.mean p)
    (hc : ∀ i, ∑ j, C i j = n • Rim.mean p)
    (a : ℝ) (hn : 0 ≤ a) (M : End2)
    (hid : ∀ H : C(E,ℝ), ∑ i, weight i * (∑ j, tri H (A i j) (B i j) (C i j)) =
      a * score H p + speed H p (atList (adjusted p) M)) :
    Published P n := by
  by_contra hfail
  obtain ⟨G,hG⟩ := price_on_input hp h hfail
  have hrow (i) := hG.rows _ _ _ (ha i) (hb i) (hc i)
  obtain ⟨k,hk⟩ := hk
  have hpos : 0 < ∑ i, weight i * (∑ j, tri G (A i j) (B i j) (C i j)) :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (hrow i).le)
      ⟨k,Finset.mem_univ _,mul_pos hk (hrow k)⟩
  rw [hid,hG.velocity,add_zero] at hpos
  exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos hn hG.negative.le)

end PentMix.Table.Vary
