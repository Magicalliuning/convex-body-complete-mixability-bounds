import SkewOutHiData
import SkewOutChart
import BiFast

/-! End-to-end proof of 3-copy complete mixability for every two-parallel-side
convex pentagon in the entire unbounded out-of-band region `0 < u ≤ 1/2`,
`0 < v < u / (1 + u)` (and by symmetry `0 < v ≤ 1/2`, `0 < u < v / (1 + v)`).
Verified from 5 Birkhoff 3x3 blocks via `BirkhoffShared.published_of_shared`. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.SkewOutHi
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open PentMix.Table.Param.SkewOut PentMix.Table.Param.Bi PentMix.Table.Param.Birkhoff
open Normalize

def pt (x y : ℝ) : Fin 8 → E
  | 0 => O
  | 1 => B (scaleST (1 + x) y)
  | 2 => C (scaleST (1 + x) y) (cutUST (1 + x) y)
  | 3 => D (scaleST (1 + x) y) (cutVST (1 + x) y)
  | 4 => E₀ (scaleST (1 + x) y)
  | 5 => p5ST (1 + x) y
  | 6 => p6ST (1 + x) y
  | 7 => p7ST (1 + x) y

lemma val_negPoly (x y : ℝ) (p : Poly) : val x y (negPoly p) = -val x y p := by
  unfold negPoly
  rw [BiFast.val_map_scale]; norm_num

lemma atR_pos_of_head_pos {y : ℝ} (hy : 0 < y) : ∀ v : Vec,
    (∀ k ∈ v, 0 ≤ k) → (∃ k ∈ v, 0 < k) → 0 < atR y v
  | [], _, ⟨_, hm, _⟩ => by simp at hm
  | a :: rest, hnn, hpos => by
    rw [atR]
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hnn a (by simp)
    have hrest : 0 ≤ atR y rest := by
      have hsub : ∀ k ∈ rest, 0 ≤ k := fun k hk => hnn k (by simp [hk])
      clear hpos ha hnn
      induction rest with
      | nil => simp [atR]
      | cons b r ih =>
        rw [atR]
        have hb : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsub b (by simp)
        have hr : 0 ≤ atR y r := ih fun k hk => hsub k (by simp [hk])
        nlinarith
    rcases hpos with ⟨k, hk, hkp⟩
    simp only [List.mem_cons] at hk
    rcases hk with rfl | hkr
    · have hap : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkp
      nlinarith
    · have hrp : 0 < atR y rest := atR_pos_of_head_pos hy rest (fun z hz => hnn z (by simp [hz])) ⟨k, hkr, hkp⟩
      nlinarith

def row0Pos : Poly → Bool
  | [] => false
  | u :: _ => u.any (fun k => decide (0 < k))

lemma val_pos_of_row0 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) {p : Poly}
    (hnn : nn p = true) (h0 : row0Pos p = true) :
    0 < val x y p := by
  cases p with
  | nil => simp [row0Pos] at h0
  | cons u rest =>
    rw [val]
    have hnn_u : ∀ k ∈ u, 0 ≤ k := by
      simp only [nn, good, List.all_cons, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnn
      exact hnn.1
    have hnn_rest : nn rest = true := by
      simp only [nn, List.all_cons, Bool.and_eq_true] at hnn
      exact hnn.2
    have hex : ∃ k ∈ u, 0 < k := by
      simpa [row0Pos, List.any_eq_true, decide_eq_true_eq] using h0
    have hu : 0 < atR y u := atR_pos_of_head_pos hy u hnn_u hex
    have hr : 0 ≤ val x y rest := Bi.nonneg rest hnn_rest hx hy.le
    nlinarith

def triPts (x y : ℝ) (t : Fin 24) : E × E × E := match t.1 with
  | 0 => (pt x y 0, pt x y 1, pt x y 3)
  | 1 => (pt x y 0, pt x y 1, pt x y 4)
  | 2 => (pt x y 0, pt x y 1, pt x y 6)
  | 3 => (pt x y 0, pt x y 1, pt x y 7)
  | 4 => (pt x y 0, pt x y 3, pt x y 4)
  | 5 => (pt x y 0, pt x y 4, pt x y 6)
  | 6 => (pt x y 0, pt x y 4, pt x y 7)
  | 7 => (pt x y 0, pt x y 6, pt x y 7)
  | 8 => (pt x y 1, pt x y 2, pt x y 3)
  | 9 => (pt x y 1, pt x y 2, pt x y 4)
  | 10 => (pt x y 1, pt x y 2, pt x y 6)
  | 11 => (pt x y 1, pt x y 2, pt x y 7)
  | 12 => (pt x y 1, pt x y 3, pt x y 5)
  | 13 => (pt x y 1, pt x y 4, pt x y 5)
  | 14 => (pt x y 1, pt x y 4, pt x y 6)
  | 15 => (pt x y 1, pt x y 5, pt x y 6)
  | 16 => (pt x y 1, pt x y 5, pt x y 7)
  | 17 => (pt x y 2, pt x y 3, pt x y 4)
  | 18 => (pt x y 2, pt x y 4, pt x y 7)
  | 19 => (pt x y 2, pt x y 6, pt x y 7)
  | 20 => (pt x y 3, pt x y 4, pt x y 5)
  | 21 => (pt x y 4, pt x y 5, pt x y 6)
  | 22 => (pt x y 4, pt x y 5, pt x y 7)
  | _ => (pt x y 5, pt x y 6, pt x y 7)

set_option linter.unusedSimpArgs false in
private lemma det_tri_0 (x y : ℝ) :
    det (pt x y 0) (pt x y 1) (pt x y 3) = scaleST (1 + x) y * ((1 : ℝ) * val x y dPoly0) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly0, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_1 (x y : ℝ) :
    det (pt x y 0) (pt x y 1) (pt x y 4) = scaleST (1 + x) y * ((1 : ℝ) * val x y dPoly1) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly1, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_2 (x y : ℝ) :
    det (pt x y 0) (pt x y 1) (pt x y 6) = scaleST (1 + x) y * ((1 : ℝ) * val x y dPoly2) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly2, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_3 (x y : ℝ) :
    det (pt x y 0) (pt x y 1) (pt x y 7) = scaleST (1 + x) y * ((1 : ℝ) * val x y dPoly3) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly3, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_4 (x y : ℝ) :
    det (pt x y 0) (pt x y 3) (pt x y 4) = scaleST (1 + x) y * ((1 : ℝ) * val x y dPoly4) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly4, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_5 (x y : ℝ) :
    det (pt x y 0) (pt x y 4) (pt x y 6) = scaleST (1 + x) y * ((-1 : ℝ) * val x y dPoly5) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly5, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_6 (x y : ℝ) :
    det (pt x y 0) (pt x y 4) (pt x y 7) = scaleST (1 + x) y * ((-1 : ℝ) * val x y dPoly6) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly6, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_7 (x y : ℝ) :
    det (pt x y 0) (pt x y 6) (pt x y 7) = scaleST (1 + x) y * ((1 : ℝ) * val x y dPoly7) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly7, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_8 (x y : ℝ) :
    det (pt x y 1) (pt x y 2) (pt x y 3) = scaleST (1 + x) y * ((1 : ℝ) * val x y dPoly8) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly8, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_9 (x y : ℝ) :
    det (pt x y 1) (pt x y 2) (pt x y 4) = scaleST (1 + x) y * ((1 : ℝ) * val x y dPoly9) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly9, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_10 (x y : ℝ) :
    det (pt x y 1) (pt x y 2) (pt x y 6) = scaleST (1 + x) y * ((1 : ℝ) * val x y dPoly10) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly10, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_11 (x y : ℝ) :
    det (pt x y 1) (pt x y 2) (pt x y 7) = scaleST (1 + x) y * ((1 : ℝ) * val x y dPoly11) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly11, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_12 (x y : ℝ) :
    det (pt x y 1) (pt x y 3) (pt x y 5) = scaleST (1 + x) y * ((1 : ℝ) * val x y dPoly12) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly12, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_13 (x y : ℝ) :
    det (pt x y 1) (pt x y 4) (pt x y 5) = scaleST (1 + x) y * ((-1 : ℝ) * val x y dPoly13) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly13, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_14 (x y : ℝ) :
    det (pt x y 1) (pt x y 4) (pt x y 6) = scaleST (1 + x) y * ((1 : ℝ) * val x y dPoly14) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly14, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_15 (x y : ℝ) :
    det (pt x y 1) (pt x y 5) (pt x y 6) = scaleST (1 + x) y * ((1 : ℝ) * val x y dPoly15) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly15, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_16 (x y : ℝ) :
    det (pt x y 1) (pt x y 5) (pt x y 7) = scaleST (1 + x) y * ((1 : ℝ) * val x y dPoly16) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly16, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_17 (x y : ℝ) :
    det (pt x y 2) (pt x y 3) (pt x y 4) = scaleST (1 + x) y * ((1 : ℝ) * val x y dPoly17) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly17, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_18 (x y : ℝ) :
    det (pt x y 2) (pt x y 4) (pt x y 7) = scaleST (1 + x) y * ((1 : ℝ) * val x y dPoly18) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly18, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_19 (x y : ℝ) :
    det (pt x y 2) (pt x y 6) (pt x y 7) = scaleST (1 + x) y * ((-1 : ℝ) * val x y dPoly19) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly19, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_20 (x y : ℝ) :
    det (pt x y 3) (pt x y 4) (pt x y 5) = scaleST (1 + x) y * ((1 : ℝ) * val x y dPoly20) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly20, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_21 (x y : ℝ) :
    det (pt x y 4) (pt x y 5) (pt x y 6) = scaleST (1 + x) y * ((-1 : ℝ) * val x y dPoly21) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly21, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_22 (x y : ℝ) :
    det (pt x y 4) (pt x y 5) (pt x y 7) = scaleST (1 + x) y * ((-1 : ℝ) * val x y dPoly22) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly22, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring
set_option linter.unusedSimpArgs false in
private lemma det_tri_23 (x y : ℝ) :
    det (pt x y 5) (pt x y 6) (pt x y 7) = scaleST (1 + x) y * ((-1 : ℝ) * val x y dPoly23) := by
  simp only [pt, O, B, C, D, E₀, p5ST, p6ST, p7ST, scaleST, cutUST, cutVST, Dst, det, x0, x1,
    dPoly23, val, atR, Int.cast_ofNat, Int.cast_zero, Int.cast_one, Int.cast_neg]
  ring

lemma det_tri (x y : ℝ) (t : Fin 24) :
    det (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 =
      scaleST (1 + x) y * ((triSgn t : ℝ) * val x y (DPoly t)) := by
  fin_cases t
  · simpa [triPts, triSgn, DPoly] using det_tri_0 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_1 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_2 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_3 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_4 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_5 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_6 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_7 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_8 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_9 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_10 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_11 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_12 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_13 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_14 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_15 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_16 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_17 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_18 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_19 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_20 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_21 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_22 x y
  · simpa [triPts, triSgn, DPoly] using det_tri_23 x y

lemma D_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (t : Fin 24) : 0 < val x y (DPoly t) := by
  apply val_pos_of_row0 hx hy (D_nn t)
  revert t; decide

lemma W_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : 0 < val x y WPoly := by
  apply val_pos_of_row0 hx hy W_nn
  decide

def XBlk (x y : ℝ) (r : Fin 5) : Fin 3 → E := match r.1 with
  | 0 => ![pt x y 0, pt x y 2, pt x y 5]
  | 1 => ![pt x y 1, pt x y 4, pt x y 6]
  | 2 => ![pt x y 1, pt x y 4, pt x y 6]
  | 3 => ![pt x y 1, pt x y 4, pt x y 6]
  | _ => ![pt x y 1, pt x y 4, pt x y 6]
def YBlk (x y : ℝ) (r : Fin 5) : Fin 3 → E := match r.1 with
  | 0 => ![pt x y 4, pt x y 1, pt x y 6]
  | 1 => ![pt x y 4, pt x y 6, pt x y 1]
  | 2 => ![pt x y 3, pt x y 1, pt x y 7]
  | 3 => ![pt x y 3, pt x y 7, pt x y 1]
  | _ => ![pt x y 7, pt x y 3, pt x y 1]
def ZBlk (x y : ℝ) (r : Fin 5) : Fin 3 → E := match r.1 with
  | 0 => ![pt x y 1, pt x y 4, pt x y 6]
  | 1 => ![pt x y 1, pt x y 4, pt x y 6]
  | 2 => ![pt x y 0, pt x y 2, pt x y 5]
  | 3 => ![pt x y 0, pt x y 2, pt x y 5]
  | _ => ![pt x y 0, pt x y 2, pt x y 5]

lemma XBlk_mem {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (r : Fin 5) :
    XBlk x y r ∈ Dual.slice 3 (Skew.beveled (scaleST (1 + x) y) (cutUST (1 + x) y) (cutVST (1 + x) y)) (sumST (1 + x) y) := by
  have hs : 0 < 1 + x := by linarith
  fin_cases r
  · exact (by simpa [XBlk, YBlk, ZBlk, pt] using slice_X3_ST hs hy)
  · exact (by simpa [XBlk, YBlk, ZBlk, pt] using slice_Y3_ST hs hy)
  · exact (by simpa [XBlk, YBlk, ZBlk, pt] using slice_Y3_ST hs hy)
  · exact (by simpa [XBlk, YBlk, ZBlk, pt] using slice_Y3_ST hs hy)
  · exact (by simpa [XBlk, YBlk, ZBlk, pt] using slice_Y3_ST hs hy)
lemma YBlk_mem {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (r : Fin 5) :
    YBlk x y r ∈ Dual.slice 3 (Skew.beveled (scaleST (1 + x) y) (cutUST (1 + x) y) (cutVST (1 + x) y)) (sumST (1 + x) y) := by
  have hs : 0 < 1 + x := by linarith
  fin_cases r
  · exact (by
    let σ : Equiv.Perm (Fin 3) := ⟨fun i => ![(1 : Fin 3), 0, 2] i, fun i => ![(1 : Fin 3), 0, 2] i, by decide, by decide⟩
    have h := perm_slice (slice_Y3_ST hs hy) σ
    convert h using 1; ext i; fin_cases i <;> rfl)
  · exact (by
    let σ : Equiv.Perm (Fin 3) := ⟨fun i => ![(1 : Fin 3), 2, 0] i, fun i => ![(2 : Fin 3), 0, 1] i, by decide, by decide⟩
    have h := perm_slice (slice_Y3_ST hs hy) σ
    convert h using 1; ext i; fin_cases i <;> rfl)
  · exact (by
    let σ : Equiv.Perm (Fin 3) := ⟨fun i => ![(1 : Fin 3), 0, 2] i, fun i => ![(1 : Fin 3), 0, 2] i, by decide, by decide⟩
    have h := perm_slice (slice_Z3_ST hs hy) σ
    convert h using 1; ext i; fin_cases i <;> rfl)
  · exact (by
    let σ : Equiv.Perm (Fin 3) := ⟨fun i => ![(1 : Fin 3), 2, 0] i, fun i => ![(2 : Fin 3), 0, 1] i, by decide, by decide⟩
    have h := perm_slice (slice_Z3_ST hs hy) σ
    convert h using 1; ext i; fin_cases i <;> rfl)
  · exact (by
    let σ : Equiv.Perm (Fin 3) := ⟨fun i => ![(2 : Fin 3), 1, 0] i, fun i => ![(2 : Fin 3), 1, 0] i, by decide, by decide⟩
    have h := perm_slice (slice_Z3_ST hs hy) σ
    convert h using 1; ext i; fin_cases i <;> rfl)
lemma ZBlk_mem {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (r : Fin 5) :
    ZBlk x y r ∈ Dual.slice 3 (Skew.beveled (scaleST (1 + x) y) (cutUST (1 + x) y) (cutVST (1 + x) y)) (sumST (1 + x) y) := by
  have hs : 0 < 1 + x := by linarith
  fin_cases r
  · exact (by simpa [XBlk, YBlk, ZBlk, pt] using slice_Y3_ST hs hy)
  · exact (by simpa [XBlk, YBlk, ZBlk, pt] using slice_Y3_ST hs hy)
  · exact (by simpa [XBlk, YBlk, ZBlk, pt] using slice_X3_ST hs hy)
  · exact (by simpa [XBlk, YBlk, ZBlk, pt] using slice_X3_ST hs hy)
  · exact (by simpa [XBlk, YBlk, ZBlk, pt] using slice_X3_ST hs hy)

set_option linter.unusedSimpArgs false in
lemma edge_balance {x y : ℝ} (F : E → E → ℝ) (hF : PathLaw F) :
    ∑ t : Fin 24, (triSgn t : ℝ) * val x y (CPoly t) *
      circulation F (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 =
      (3 : ℝ) * val x y WPoly *
        boundary F (pt x y 0) (pt x y 1) (pt x y 2) (pt x y 3) (pt x y 4) := by
  have he0 := Bi.verified _ _ edge_ok_0 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he0
  have he1 := Bi.verified _ _ edge_ok_1 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he1
  have he2 := Bi.verified _ _ edge_ok_2 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he2
  have he3 := Bi.verified _ _ edge_ok_3 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he3
  have he4 := Bi.verified _ _ edge_ok_4 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he4
  have he5 := Bi.verified _ _ edge_ok_5 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he5
  have he6 := Bi.verified _ _ edge_ok_6 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he6
  have he7 := Bi.verified _ _ edge_ok_7 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he7
  have he8 := Bi.verified _ _ edge_ok_8 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he8
  have he9 := Bi.verified _ _ edge_ok_9 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he9
  have he10 := Bi.verified _ _ edge_ok_10 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he10
  have he11 := Bi.verified _ _ edge_ok_11 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he11
  have he12 := Bi.verified _ _ edge_ok_12 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he12
  have he13 := Bi.verified _ _ edge_ok_13 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he13
  have he14 := Bi.verified _ _ edge_ok_14 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he14
  have he15 := Bi.verified _ _ edge_ok_15 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he15
  have he16 := Bi.verified _ _ edge_ok_16 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he16
  have he17 := Bi.verified _ _ edge_ok_17 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he17
  have he18 := Bi.verified _ _ edge_ok_18 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he18
  have he19 := Bi.verified _ _ edge_ok_19 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he19
  have he20 := Bi.verified _ _ edge_ok_20 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he20
  have he21 := Bi.verified _ _ edge_ok_21 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he21
  have he22 := Bi.verified _ _ edge_ok_22 x y
  simp only [sumPoly, List.foldr_cons, List.foldr_nil, plus_apply, val_negPoly, BiFast.val_map_scale, val, add_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at he22
  have hskew : ∀ a b : E, F b a = -F a b := fun a b => by linarith only [hF.1 a b]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    triSgn, CPoly, triPts, circulation, boundary, add_zero, Int.cast_one, Int.cast_neg]
  simp only [hskew (pt x y 0) (pt x y 3), hskew (pt x y 1) (pt x y 3), hskew (pt x y 0) (pt x y 4), hskew (pt x y 1) (pt x y 4), hskew (pt x y 2) (pt x y 4), hskew (pt x y 1) (pt x y 5), hskew (pt x y 3) (pt x y 5), hskew (pt x y 0) (pt x y 6), hskew (pt x y 1) (pt x y 6), hskew (pt x y 4) (pt x y 6), hskew (pt x y 0) (pt x y 7), hskew (pt x y 1) (pt x y 7), hskew (pt x y 2) (pt x y 7), hskew (pt x y 4) (pt x y 7), hskew (pt x y 5) (pt x y 7)]
  linear_combination F (pt x y 0) (pt x y 1) * he0 + F (pt x y 0) (pt x y 3) * he1 + F (pt x y 0) (pt x y 4) * he2 + F (pt x y 0) (pt x y 6) * he3 + F (pt x y 0) (pt x y 7) * he4 + F (pt x y 1) (pt x y 2) * he5 + F (pt x y 1) (pt x y 3) * he6 + F (pt x y 1) (pt x y 4) * he7 + F (pt x y 1) (pt x y 5) * he8 + F (pt x y 1) (pt x y 6) * he9 + F (pt x y 1) (pt x y 7) * he10 + F (pt x y 2) (pt x y 3) * he11 + F (pt x y 2) (pt x y 4) * he12 + F (pt x y 2) (pt x y 6) * he13 + F (pt x y 2) (pt x y 7) * he14 + F (pt x y 3) (pt x y 4) * he15 + F (pt x y 3) (pt x y 5) * he16 + F (pt x y 4) (pt x y 5) * he17 + F (pt x y 4) (pt x y 6) * he18 + F (pt x y 4) (pt x y 7) * he19 + F (pt x y 5) (pt x y 6) * he20 + F (pt x y 5) (pt x y 7) * he21 + F (pt x y 6) (pt x y 7) * he22

private lemma MPoly_none : ∀ (r : Fin 5) (i j : Fin 3), slotMap r i j = none → MPoly r i j = [] := by
  decide +kernel

private lemma det_slot_ne {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (r : Fin 5) (i j : Fin 3) (t : Fin 24)
    (h : slotMap r i j = some t) : det (XBlk x y r i) (YBlk x y r i) (ZBlk x y r j) ≠ 0 := by
  have hsc : 0 < scaleST (1 + x) y := (size_st (by linarith) hy).r0
  have hdet_t : det (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 ≠ 0 := by
    rw [det_tri]; have hs1 : (triSgn t : ℝ) ≠ 0 := by fin_cases t <;> norm_num [triSgn]
    exact mul_ne_zero hsc.ne' (mul_ne_zero hs1 (D_pos hx hy t).ne')
  fin_cases r <;> fin_cases i <;> fin_cases j
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_last_swap]; exact neg_ne_zero.mpr hdet_t
  · simp [slotMap] at h
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; exact hdet_t
  · simp [slotMap] at h
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_swap]; exact neg_ne_zero.mpr hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_swap]; exact neg_ne_zero.mpr hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_next]; exact hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_next]; exact hdet_t
  · simp [slotMap] at h
  · simp [slotMap] at h
  · simp [slotMap] at h
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; exact hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_next]; exact hdet_t
  · simp [slotMap] at h
  · simp [slotMap] at h
  · simp [slotMap] at h
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_prev]; exact hdet_t
  · simp [slotMap] at h
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_next]; exact hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_last_swap]; exact neg_ne_zero.mpr hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; exact hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_rev]; exact neg_ne_zero.mpr hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_prev]; exact hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_swap]; exact neg_ne_zero.mpr hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_next]; exact hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_next]; exact hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_next]; exact hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_next]; exact hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_last_swap]; exact neg_ne_zero.mpr hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; exact hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_next]; exact hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_next]; exact hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_last_swap]; exact neg_ne_zero.mpr hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_rev]; exact neg_ne_zero.mpr hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_prev]; exact hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_prev]; exact hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_next]; exact hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_last_swap]; exact neg_ne_zero.mpr hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_last_swap]; exact neg_ne_zero.mpr hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_rev]; exact neg_ne_zero.mpr hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_rev]; exact neg_ne_zero.mpr hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_swap]; exact neg_ne_zero.mpr hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_rev]; exact neg_ne_zero.mpr hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_prev]; exact hdet_t
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts] at hdet_t ⊢; rw [det_prev]; exact hdet_t

private lemma circ_slot_eq (x y : ℝ) (r : Fin 5) (i j : Fin 3) (t : Fin 24)
    (h : slotMap r i j = some t) (F : E → E → ℝ) (hF : PathLaw F) :
    circulation F (XBlk x y r i) (YBlk x y r i) (ZBlk x y r j) / det (XBlk x y r i) (YBlk x y r i) (ZBlk x y r j) =
      circulation F (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 / det (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 := by
  fin_cases r <;> fin_cases i <;> fin_cases j
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_last_swap hF _ _ _
  · simp [slotMap] at h
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact rfl
  · simp [slotMap] at h
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_swap hF _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_swap hF _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_next F _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_next F _ _ _
  · simp [slotMap] at h
  · simp [slotMap] at h
  · simp [slotMap] at h
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact rfl
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_next F _ _ _
  · simp [slotMap] at h
  · simp [slotMap] at h
  · simp [slotMap] at h
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_prev F _ _ _
  · simp [slotMap] at h
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_next F _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_last_swap hF _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact rfl
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_rev hF _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_prev F _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_swap hF _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_next F _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_next F _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_next F _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_next F _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_last_swap hF _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact rfl
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_next F _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_next F _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_last_swap hF _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_rev hF _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_prev F _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_prev F _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_next F _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_last_swap hF _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_last_swap hF _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_rev hF _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_rev hF _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_swap hF _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_rev hF _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_prev F _ _ _
  · simp only [slotMap, Option.some.injEq] at h; subst h; simp only [XBlk, YBlk, ZBlk, triPts]; exact circ_div_det_prev F _ _ _

theorem st_sge1 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Published (Skew.beveled (scaleST (1 + x) y) (cutUST (1 + x) y) (cutVST (1 + x) y)) 3 := by
  have hs : 0 < 1 + x := by linarith
  have hsz := size_st hs hy
  have hsc : 0 < scaleST (1 + x) y := hsz.r0
  exact published_of_shared hsz.pent hsz.order.cycle hx hy.le hsc
    (XBlk x y) (YBlk x y) (ZBlk x y) (XBlk_mem hx hy) (YBlk_mem hx hy) (ZBlk_mem hx hy)
    MPoly TrPoly M_nn M_row M_col (triPts x y) triSgn (by intro t; fin_cases t <;> decide)
    DPoly CPoly (det_tri x y) (fun t => (D_pos hx hy t).ne') slotMap
    MPoly_none (det_slot_ne hx hy) (circ_slot_eq x y) agg_ok WPoly (W_pos hx hy)
    (by intro F hF; simpa [pt] using edge_balance (x := x) (y := y) F hF)

/-- 3-copy complete mixability for every beveled square `0 < u ≤ 1/2`, `0 < v < u / (1 + u)`. -/
theorem out_band_hi {u v : ℝ} (hu : 0 < u) (hu_half : u ≤ 1 / 2) (hv : 0 < v)
    (hout : v * (1 + u) < u) : Published (Skew.beveled 1 u v) 3 := by
  have hu1 : u < 1 := by linarith
  obtain ⟨s, t, hs, ht, rfl, rfl⟩ := st_inv hu hu1 hv hout
  have hs1 : 1 ≤ s := by
    have h1 : 0 < 1 + s := by linarith
    have h2 : 2 ≤ 1 + s := by
      have := (div_le_iff₀ h1).mp hu_half
      linarith
    linarith
  have hsub := st_sge1 (x := s - 1) (y := t) (by linarith) ht
  have heq : 1 + (s - 1) = s := by ring
  rw [heq] at hsub
  exact unscale_st hs ht hsub

end PentMix.Table.Param.SkewOutHi
