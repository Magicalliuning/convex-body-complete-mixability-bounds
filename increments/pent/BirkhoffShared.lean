import BirkhoffBi

/-! Shared-triangle Birkhoff–von Neumann polynomial verification engine for ANY
copy count `n ≥ 1`, ANY number of blocks `m`, and ANY bivariate polynomial chart
`(x, y) ∈ [0, ∞)²`.

Each block `r : Fin m` supplies a nonnegative `n × n` matrix of polynomials
`M r i j` with constant row and column sum `Tr r`, checked by `decide +kernel`.
Individual entries `M r i j` do NOT need to be divisible by `det(X r i, Y r i, Z r j)`;
only the aggregated sum over all block entries mapping to each unordered triangle
`T t` must equal `D t * C t` (checked by `decide +kernel`), where
`det(T t) = g_scale * (sgn t * val x y (D t))`. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Birkhoff
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Bi

lemma circ_next (F : E → E → ℝ) (a b c : E) :
    circulation F b c a = circulation F a b c := by
  unfold circulation; ring

lemma circ_prev (F : E → E → ℝ) (a b c : E) :
    circulation F c a b = circulation F a b c := by
  unfold circulation; ring

lemma circ_swap {F : E → E → ℝ} (hf : PathLaw F) (a b c : E) :
    circulation F b a c = -circulation F a b c := by
  unfold circulation; linarith only [hf.1 a b, hf.1 b c, hf.1 c a]

lemma circ_last_swap {F : E → E → ℝ} (hf : PathLaw F) (a b c : E) :
    circulation F a c b = -circulation F a b c := by
  unfold circulation; linarith only [hf.1 a b, hf.1 b c, hf.1 c a]

lemma circ_rev {F : E → E → ℝ} (hf : PathLaw F) (a b c : E) :
    circulation F c b a = -circulation F a b c := by
  unfold circulation; linarith only [hf.1 a b, hf.1 b c, hf.1 c a]

lemma det_prev (a b c : E) : det c a b = det a b c := by unfold det; ring
lemma det_rev (a b c : E) : det c b a = -det a b c := by unfold det; ring

lemma circ_div_det_next (F : E → E → ℝ) (a b c : E) :
    circulation F b c a / det b c a = circulation F a b c / det a b c := by
  rw [circ_next, det_next]

lemma circ_div_det_prev (F : E → E → ℝ) (a b c : E) :
    circulation F c a b / det c a b = circulation F a b c / det a b c := by
  rw [circ_prev, det_prev]

lemma circ_div_det_swap {F : E → E → ℝ} (hf : PathLaw F) (a b c : E) :
    circulation F b a c / det b a c = circulation F a b c / det a b c := by
  rw [circ_swap hf, det_swap, neg_div_neg_eq]

lemma circ_div_det_last_swap {F : E → E → ℝ} (hf : PathLaw F) (a b c : E) :
    circulation F a c b / det a c b = circulation F a b c / det a b c := by
  rw [circ_last_swap hf, det_last_swap, neg_div_neg_eq]

lemma circ_div_det_rev {F : E → E → ℝ} (hf : PathLaw F) (a b c : E) :
    circulation F c b a / det c b a = circulation F a b c / det a b c := by
  rw [circ_rev hf, det_rev, neg_div_neg_eq]

/-- Aggregate all `M r i j` polynomials whose `slot r i j = some t`. -/
def aggPoly {m n K : ℕ} (M : Fin m → Fin n → Fin n → Poly)
    (slot : Fin m → Fin n → Fin n → Option (Fin K)) (t : Fin K) : Poly :=
  sumPoly (List.ofFn fun r : Fin m =>
    sumPoly (List.ofFn fun i : Fin n =>
      sumPoly (List.ofFn fun j : Fin n =>
        if slot r i j = some t then M r i j else [])))

lemma val_aggPoly {m n K : ℕ} (x y : ℝ) (M : Fin m → Fin n → Fin n → Poly)
    (slot : Fin m → Fin n → Fin n → Option (Fin K)) (t : Fin K) :
    val x y (aggPoly M slot t) =
      ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin n,
        if slot r i j = some t then val x y (M r i j) else 0 := by
  unfold aggPoly
  simp_rw [val_sum_ofFn]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [val]

/-- Master soundness theorem for shared-triangle Birkhoff–von Neumann polynomial
certificates. Proves `Published P n` directly from kernel-checked `Bi.nn` and `Bi.eq`
identities. -/
theorem published_of_shared {P : Set E} {a b c d e s : E} {n m K : ℕ} [NeZero n]
    (hp : IsPentagon P) (hk : Cycle P a b c d e)
    {x y g_scale : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hg : 0 < g_scale)
    (X Y Z : Fin m → Fin n → E)
    (hX : ∀ r, X r ∈ Dual.slice n P s)
    (hY : ∀ r, Y r ∈ Dual.slice n P s)
    (hZ : ∀ r, Z r ∈ Dual.slice n P s)
    (M : Fin m → Fin n → Fin n → Poly)
    (Tr : Fin m → Poly)
    (hMnn : ∀ r i j, nn (M r i j) = true)
    (hMrow : ∀ r i, Bi.eq (sumPoly (List.ofFn (M r i))) (Tr r) = true)
    (hMcol : ∀ r j, Bi.eq (sumPoly (List.ofFn fun i => M r i j)) (Tr r) = true)
    (T : Fin K → E × E × E)
    (sgn : Fin K → ℤ)
    (hsgn : ∀ t, sgn t = 1 ∨ sgn t = -1)
    (D C : Fin K → Poly)
    (hDdet : ∀ t, det (T t).1 (T t).2.1 (T t).2.2 = g_scale * ((sgn t : ℝ) * val x y (D t)))
    (hDne : ∀ t, val x y (D t) ≠ 0)
    (slot : Fin m → Fin n → Fin n → Option (Fin K))
    (hslot_none : ∀ r i j, slot r i j = none → M r i j = [])
    (hslot_det : ∀ r i j t, slot r i j = some t → det (X r i) (Y r i) (Z r j) ≠ 0)
    (hslot_circ : ∀ r i j t, slot r i j = some t → ∀ F, PathLaw F →
      circulation F (X r i) (Y r i) (Z r j) / det (X r i) (Y r i) (Z r j) =
        circulation F (T t).1 (T t).2.1 (T t).2.2 / det (T t).1 (T t).2.1 (T t).2.2)
    (hagg : ∀ t : Fin K, Bi.eq (aggPoly M slot t) (times (D t) (C t)) = true)
    (W : Poly) (hWpos : 0 < val x y W)
    (hedge : ∀ F : E → E → ℝ, PathLaw F →
      ∑ t : Fin K, (sgn t : ℝ) * val x y (C t) * circulation F (T t).1 (T t).2.1 (T t).2.2 =
        (n : ℝ) * val x y W * boundary F a b c d e) :
    Published P n := by
  let coef : Fin m → Fin n → Fin n → ℝ := fun r i j =>
    match slot r i j with
    | none => 0
    | some _ => val x y (M r i j) / det (X r i) (Y r i) (Z r j)
  have hB : ∀ r, Block P s n (X r) (Y r) (Z r) (coef r) (fun i j => val x y (M r i j)) := by
    intro r
    refine ⟨hX r, hY r, hZ r, ?_, val x y (Tr r),
      scaledDS_of_bi hx hy (hMnn r) (hMrow r) (hMcol r)⟩
    intro i j
    dsimp only [coef]
    cases h : slot r i j with
    | none =>
      rw [hslot_none r i j h, mul_zero]; simp [val]
    | some t =>
      exact mul_div_cancel₀ _ (hslot_det r i j t h)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hW_scaled : 0 < (n : ℝ) * val x y W / g_scale := by positivity
  refine published_of_blocks hp hk hW_scaled X Y Z coef
    (fun r i j => val x y (M r i j)) hB ?_
  intro F hF
  have hterm : ∀ r i j,
      coef r i j * circulation F (X r i) (Y r i) (Z r j) =
        ∑ t : Fin K, (if slot r i j = some t then val x y (M r i j) else 0) *
          (circulation F (T t).1 (T t).2.1 (T t).2.2 / det (T t).1 (T t).2.1 (T t).2.2) := by
    intro r i j
    dsimp only [coef]
    cases h : slot r i j with
    | none => simp
    | some t =>
      rw [Finset.sum_eq_single t]
      · simp only [↓reduceIte]
        rw [div_mul_eq_mul_div, mul_div_assoc, hslot_circ r i j t h F hF]
      · intro t' _ hne
        have : some t ≠ some t' := fun heq => hne (Option.some.inj heq).symm
        simp [this]
      · intro hmem; exact absurd (Finset.mem_univ t) hmem
  calc ∑ r : Fin m, blockSum (X r) (Y r) (Z r) (coef r) F
      = ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin n,
          ∑ t : Fin K, (if slot r i j = some t then val x y (M r i j) else 0) *
            (circulation F (T t).1 (T t).2.1 (T t).2.2 / det (T t).1 (T t).2.1 (T t).2.2) := by
        unfold blockSum
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => hterm r i j
    _ = ∑ t : Fin K,
          (∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin n,
            if slot r i j = some t then val x y (M r i j) else 0) *
          (circulation F (T t).1 (T t).2.1 (T t).2.2 / det (T t).1 (T t).2.1 (T t).2.2) := by
        simp_rw [Finset.sum_mul]
        have h1 : ∀ r i, (∑ j : Fin n, ∑ t : Fin K,
            (if slot r i j = some t then val x y (M r i j) else 0) *
              (circulation F (T t).1 (T t).2.1 (T t).2.2 / det (T t).1 (T t).2.1 (T t).2.2)) =
            ∑ t : Fin K, ∑ j : Fin n,
              (if slot r i j = some t then val x y (M r i j) else 0) *
                (circulation F (T t).1 (T t).2.1 (T t).2.2 / det (T t).1 (T t).2.1 (T t).2.2) :=
          fun _ _ => Finset.sum_comm
        have h2 : ∀ r, (∑ i : Fin n, ∑ t : Fin K, ∑ j : Fin n,
            (if slot r i j = some t then val x y (M r i j) else 0) *
              (circulation F (T t).1 (T t).2.1 (T t).2.2 / det (T t).1 (T t).2.1 (T t).2.2)) =
            ∑ t : Fin K, ∑ i : Fin n, ∑ j : Fin n,
              (if slot r i j = some t then val x y (M r i j) else 0) *
                (circulation F (T t).1 (T t).2.1 (T t).2.2 / det (T t).1 (T t).2.1 (T t).2.2) :=
          fun _ => Finset.sum_comm
        simp_rw [h1, h2]
        exact Finset.sum_comm
    _ = ∑ t : Fin K,
          (val x y (D t) * val x y (C t)) *
          (circulation F (T t).1 (T t).2.1 (T t).2.2 / (g_scale * ((sgn t : ℝ) * val x y (D t)))) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← val_aggPoly, Bi.verified _ _ (hagg t) x y, times_apply, hDdet t]
    _ = (1 / g_scale) * ∑ t : Fin K,
          (sgn t : ℝ) * val x y (C t) * circulation F (T t).1 (T t).2.1 (T t).2.2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hs1 : (sgn t : ℝ) ≠ 0 := by rcases hsgn t with h | h <;> simp [h]
        have hs2 : (sgn t : ℝ) * (sgn t : ℝ) = 1 := by rcases hsgn t with h | h <;> simp [h]
        have hD := hDne t
        have hgn := hg.ne'
        field_simp [hgn, hs1, hD]
        linear_combination (val x y (C t) * circulation F (T t).1 (T t).2.1 (T t).2.2) * hs2.symm
    _ = ((n : ℝ) * val x y W / g_scale) * boundary F a b c d e := by
        rw [hedge F hF]; ring

end PentMix.Table.Param.Birkhoff
