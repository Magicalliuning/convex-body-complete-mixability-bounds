import SkewFiveBase

/-! Generic proof engine for 5-copy Birkhoff certificates:
1. `Perm3` + `isPerm3`: proves `det_slot_ne` and `circ_slot_eq` across all
   `m × 5 × 5` slots via a single `decide +kernel` check.
2. `listWeight` + `sum_eq_list_sum` + `edge_balance_fast` + `hseg_of_sym`:
   proves `edge_balance` via `Finset.sum_comm` without ever calling `ring` on
   `K + M` variables.
3. `slice5_of_perm`: proves permuted column membership in `Slice5` in 1 line. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.SkewFiveFast
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open PentMix.Table.Param.SkewOut PentMix.Table.Param.SkewFive
open PentMix.Table.Param.Bi PentMix.Table.Param.Birkhoff Normalize

inductive Perm3 | id | next | prev | swap | lastSwap | rev deriving DecidableEq

def applyPerm3 {α : Type*} : Perm3 → α × α × α → α × α × α
  | .id, (a, b, c) => (a, b, c)
  | .next, (a, b, c) => (b, c, a)
  | .prev, (a, b, c) => (c, a, b)
  | .swap, (a, b, c) => (b, a, c)
  | .lastSwap, (a, b, c) => (a, c, b)
  | .rev, (a, b, c) => (c, b, a)

def isPerm3 {α : Type*} [DecidableEq α] (t s : α × α × α) : Bool :=
  decide (s = applyPerm3 .id t) || decide (s = applyPerm3 .next t) ||
  decide (s = applyPerm3 .prev t) || decide (s = applyPerm3 .swap t) ||
  decide (s = applyPerm3 .lastSwap t) || decide (s = applyPerm3 .rev t)

lemma det_ne_of_isPerm3 {N : ℕ} (pt : Fin N → E) {a b c x y z : Fin N}
    (hp : isPerm3 (a, b, c) (x, y, z) = true)
    (hdet : det (pt a) (pt b) (pt c) ≠ 0) :
    det (pt x) (pt y) (pt z) ≠ 0 := by
  simp only [isPerm3, applyPerm3, Bool.or_eq_true, decide_eq_true_eq, Prod.mk.injEq] at hp
  rcases hp with (((((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩)
  · exact hdet
  · rw [det_next]; exact hdet
  · rw [det_prev]; exact hdet
  · rw [det_swap]; exact neg_ne_zero.mpr hdet
  · rw [det_last_swap]; exact neg_ne_zero.mpr hdet
  · rw [det_rev]; exact neg_ne_zero.mpr hdet

lemma circ_div_det_of_isPerm3 {N : ℕ} (pt : Fin N → E) {a b c x y z : Fin N}
    (hp : isPerm3 (a, b, c) (x, y, z) = true)
    (F : E → E → ℝ) (hF : PathLaw F) :
    circulation F (pt x) (pt y) (pt z) / det (pt x) (pt y) (pt z) =
      circulation F (pt a) (pt b) (pt c) / det (pt a) (pt b) (pt c) := by
  simp only [isPerm3, applyPerm3, Bool.or_eq_true, decide_eq_true_eq, Prod.mk.injEq] at hp
  rcases hp with (((((⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl⟩)
  · rfl
  · exact circ_div_det_next F _ _ _
  · exact circ_div_det_prev F _ _ _
  · exact circ_div_det_swap hF _ _ _
  · exact circ_div_det_last_swap hF _ _ _
  · exact circ_div_det_rev hF _ _ _

lemma slice5_of_perm {u v : ℝ} {N : ℕ} (pt : Fin N → E) (b c : Fin 5 → Fin N)
    (hb : (fun i => pt (b i)) ∈ Slice5 u v)
    (p : Fin 5 → Fin 5) (hp_inj : Function.Injective p)
    (heq : ∀ i, c i = b (p i)) :
    (fun i => pt (c i)) ∈ Slice5 u v := by
  refine ⟨fun i => by dsimp only; rw [heq]; exact hb.1 (p i), ?_⟩
  have hbij : Function.Bijective p := Finite.injective_iff_bijective.mp hp_inj
  calc ∑ i : Fin 5, pt (c i) = ∑ i : Fin 5, pt (b (p i)) := by simp only [heq]
    _ = ∑ i : Fin 5, pt (b i) := Fintype.sum_bijective p hbij _ _ (fun _ => rfl)
    _ = _ := hb.2

def listWeight {K : ℕ} : List (Fin K × ℤ) → Fin K → ℤ
  | [], _ => 0
  | (t', s) :: rest, t => (if t' = t then s else 0) + listWeight rest t

lemma sum_listWeight {K : ℕ} (f : Fin K → ℝ) : ∀ l : List (Fin K × ℤ),
    ∑ t : Fin K, (listWeight l t : ℝ) * f t =
      (l.map fun p => (p.2 : ℝ) * f p.1).sum
  | [] => by simp [listWeight]
  | (t', s) :: rest => by
    simp only [listWeight, Int.cast_add, add_mul, Finset.sum_add_distrib,
      List.map_cons, List.sum_cons]
    rw [sum_listWeight f rest]
    congr 1
    rw [Finset.sum_eq_single t']
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact (h (Finset.mem_univ t')).elim

lemma sum_eq_list_sum {M : ℕ} (f : Fin M → ℝ) (w : Fin M → ℤ) (l : List (Fin M × ℤ))
    (hw : ∀ e : Fin M, w e = listWeight l e) :
    ∑ e : Fin M, (w e : ℝ) * f e = (l.map fun p => (p.2 : ℝ) * f p.1).sum := by
  simp_rw [hw]; exact sum_listWeight f l

lemma sum_single_edge {M : ℕ} (edgeF : Fin M → ℝ) (e0 : Fin M) (w : Fin M → ℤ)
    (hw : ∀ e, w e = if e = e0 then 1 else 0) :
    ∑ e : Fin M, (w e : ℝ) * edgeF e = edgeF e0 := by
  rw [Finset.sum_eq_single e0]
  · rw [hw e0]; simp
  · intro b _ hb; rw [hw b]; simp [hb]
  · intro h; exact (h (Finset.mem_univ e0)).elim

lemma hseg_of_sym {N M : ℕ} (pt : Fin N → E) (edgeF : Fin M → ℝ)
    (segInc : Fin N → Fin N → Fin M → ℤ)
    (used : Fin N → Fin N → Bool)
    (F : E → E → ℝ) (hF : PathLaw F)
    (hsym_used : ∀ u v, used v u = used u v)
    (hdiag : ∀ u e, segInc u u e = 0)
    (hskew : ∀ u v e, segInc v u e = -segInc u v e)
    (hlt : ∀ u v : Fin N, u < v → used u v = true →
      F (pt u) (pt v) = ∑ e : Fin M, (segInc u v e : ℝ) * edgeF e) :
    ∀ u v : Fin N, used u v = true →
      F (pt u) (pt v) = ∑ e : Fin M, (segInc u v e : ℝ) * edgeF e := by
  intro u v huv
  rcases lt_trichotomy u v with h | rfl | h
  · exact hlt u v h huv
  · have h0 : F (pt u) (pt u) = 0 := by linarith only [hF.1 (pt u) (pt u)]
    rw [h0]
    symm; refine Finset.sum_eq_zero fun e _ => by rw [hdiag u e]; simp
  · have hsk : F (pt u) (pt v) = -F (pt v) (pt u) := by linarith only [hF.1 (pt v) (pt u)]
    rw [hsk, hlt v u h (by rw [hsym_used]; exact huv), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => by rw [hskew v u e]; simp

theorem edge_balance_fast {N K M : ℕ} {x y : ℝ}
    (pt : Fin N → E) (triIdx : Fin K → Fin N × Fin N × Fin N)
    (sgn : Fin K → ℤ) (CPoly : Fin K → Poly) (WPoly : Poly)
    (edgeF : Fin M → ℝ) (bdryF : ℝ)
    (segInc : Fin N → Fin N → Fin M → ℤ)
    (used : Fin N → Fin N → Bool)
    (edgeTerms : Fin M → List (Fin K × ℤ))
    (bDir : Fin M → ℤ)
    (F : E → E → ℝ)
    (hused : ∀ t : Fin K,
      used (triIdx t).1 (triIdx t).2.1 = true ∧
      used (triIdx t).2.1 (triIdx t).2.2 = true ∧
      used (triIdx t).2.2 (triIdx t).1 = true)
    (hseg : ∀ u v : Fin N, used u v = true →
      F (pt u) (pt v) = ∑ e : Fin M, (segInc u v e : ℝ) * edgeF e)
    (htri : ∀ (t : Fin K) (e : Fin M),
      listWeight (edgeTerms e) t =
        sgn t * (segInc (triIdx t).1 (triIdx t).2.1 e +
                 segInc (triIdx t).2.1 (triIdx t).2.2 e +
                 segInc (triIdx t).2.2 (triIdx t).1 e))
    (hedge : ∀ e : Fin M,
      ((edgeTerms e).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
        (bDir e : ℝ) * val x y WPoly)
    (hbdry : ∑ e : Fin M, (bDir e : ℝ) * edgeF e = (5 : ℝ) * bdryF) :
    ∑ t : Fin K, (sgn t : ℝ) * val x y (CPoly t) *
        circulation F (pt (triIdx t).1) (pt (triIdx t).2.1) (pt (triIdx t).2.2) =
      (5 : ℝ) * val x y WPoly * bdryF := by
  calc ∑ t : Fin K, (sgn t : ℝ) * val x y (CPoly t) *
          circulation F (pt (triIdx t).1) (pt (triIdx t).2.1) (pt (triIdx t).2.2)
      = ∑ t : Fin K, ∑ e : Fin M, (listWeight (edgeTerms e) t : ℝ) * val x y (CPoly t) * edgeF e := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hu := hused t
          rw [circulation, hseg _ _ hu.1, hseg _ _ hu.2.1, hseg _ _ hu.2.2,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          have hw := htri t e
          have hwr : (listWeight (edgeTerms e) t : ℝ) =
              (sgn t : ℝ) * ((segInc (triIdx t).1 (triIdx t).2.1 e : ℝ) +
                (segInc (triIdx t).2.1 (triIdx t).2.2 e : ℝ) +
                (segInc (triIdx t).2.2 (triIdx t).1 e : ℝ)) := by exact_mod_cast hw
          rw [hwr]; ring
    _ = ∑ e : Fin M, (∑ t : Fin K, (listWeight (edgeTerms e) t : ℝ) * val x y (CPoly t)) * edgeF e := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => by rw [Finset.sum_mul]
    _ = ∑ e : Fin M, ((bDir e : ℝ) * val x y WPoly) * edgeF e := by
          refine Finset.sum_congr rfl fun e _ => by rw [sum_listWeight, hedge e]
    _ = val x y WPoly * ∑ e : Fin M, (bDir e : ℝ) * edgeF e := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by ring
    _ = (5 : ℝ) * val x y WPoly * bdryF := by rw [hbdry]; ring


def subP (p q : Poly) : Poly := plus p (negPoly q)

lemma val_subP (x y : ℝ) (p q : Poly) : val x y (subP p q) = val x y p - val x y q := by
  rw [subP, plus_apply, val_negPoly]; ring

def denPoly (rP uRP vRP : Poly) : Poly :=
  subP (plus (plus (times rP rP) (times uRP rP)) (times vRP rP)) (times uRP vRP)

lemma sx_eq_div_of_poly {x y : ℝ} (rP uRP vRP sxRP : Poly)
    (hr : 0 < val x y rP) (hu : 0 < val x y uRP / val x y rP) (hu1 : val x y uRP / val x y rP < 1)
    (hv : 0 < val x y vRP / val x y rP) (hv1 : val x y vRP / val x y rP < 1)
    (hok : Bi.eq (scalePoly 3 (times sxRP (denPoly rP uRP vRP)))
      (scalePoly 5 (plus (times rP (denPoly rP uRP vRP))
        (plus (times uRP (times rP rP)) (times (times vRP vRP) (subP rP uRP))))) = true) :
    sx (val x y uRP / val x y rP) (val x y vRP / val x y rP) = val x y sxRP / val x y rP := by
  have hD := (denUV_pos hu hu1 hv hv1).ne'
  have hv_ok := Bi.verified _ _ hok x y
  simp only [val_scalePoly, times_apply, plus_apply, denPoly, val_subP, Int.cast_ofNat] at hv_ok
  have hrne := hr.ne'
  rw [sx, fx, eq_div_iff hrne]
  have hmul : denUV (val x y uRP / val x y rP) (val x y vRP / val x y rP) *
      (5 * (1 + (val x y uRP / val x y rP + (val x y vRP / val x y rP) ^ 2 * (1 - val x y uRP / val x y rP)) /
        denUV (val x y uRP / val x y rP) (val x y vRP / val x y rP)) / 3 * val x y rP) =
      denUV (val x y uRP / val x y rP) (val x y vRP / val x y rP) * val x y sxRP := by
    field_simp [hD]
    unfold denUV
    field_simp [hrne]
    linear_combination -hv_ok
  exact mul_left_cancel₀ hD hmul

lemma sy_eq_div_of_poly {x y : ℝ} (rP uRP vRP syRP : Poly)
    (hr : 0 < val x y rP) (hu : 0 < val x y uRP / val x y rP) (hu1 : val x y uRP / val x y rP < 1)
    (hv : 0 < val x y vRP / val x y rP) (hv1 : val x y vRP / val x y rP < 1)
    (hok : Bi.eq (scalePoly 3 (times syRP (denPoly rP uRP vRP)))
      (scalePoly 5 (plus (times rP (denPoly rP uRP vRP))
        (plus (times vRP (times rP rP)) (times (times uRP uRP) (subP rP vRP))))) = true) :
    sy (val x y uRP / val x y rP) (val x y vRP / val x y rP) = val x y syRP / val x y rP := by
  have hD := (denUV_pos hu hu1 hv hv1).ne'
  have hv_ok := Bi.verified _ _ hok x y
  simp only [val_scalePoly, times_apply, plus_apply, denPoly, val_subP, Int.cast_ofNat] at hv_ok
  have hrne := hr.ne'
  rw [sy, gy, eq_div_iff hrne]
  have hmul : denUV (val x y uRP / val x y rP) (val x y vRP / val x y rP) *
      (5 * (1 + (val x y vRP / val x y rP + (val x y uRP / val x y rP) ^ 2 * (1 - val x y vRP / val x y rP)) /
        denUV (val x y uRP / val x y rP) (val x y vRP / val x y rP)) / 3 * val x y rP) =
      denUV (val x y uRP / val x y rP) (val x y vRP / val x y rP) * val x y syRP := by
    field_simp [hD]
    unfold denUV
    field_simp [hrne]
    linear_combination -hv_ok
  exact mul_left_cancel₀ hD hmul

lemma det_xy_div {r a1 b1 a2 b2 a3 b3 : ℝ} (hr : r ≠ 0) :
    det (xy (a1 / r) (b1 / r)) (xy (a2 / r) (b2 / r)) (xy (a3 / r) (b3 / r)) =
      ((a2 - a1) * (b3 - b1) - (b2 - b1) * (a3 - a1)) / (r * r) := by
  simp only [det, x0, x1]; field_simp [hr]

end PentMix.Table.Param.SkewFiveFast
