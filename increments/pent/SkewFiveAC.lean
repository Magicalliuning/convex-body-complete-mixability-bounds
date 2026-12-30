import SkewFiveACData
import SkewFiveFast

/-! End-to-end proof of 5-copy complete mixability for Region AC (`0 < v ≤ 1/2, 2 + v ≤ sx u v`). -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.SkewFiveAC
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open PentMix.Table.Param.SkewOut PentMix.Table.Param.SkewFive
open PentMix.Table.Param.SkewFiveFast
open PentMix.Table.Param.Bi PentMix.Table.Param.Birkhoff Normalize

def rP : Poly := [[100, 430, 630, 380, 80], [200, 890, 1374, 892, 208], [100, 460, 744, 512, 128]]
def uRP : Poly := [[100, 310, 330, 140, 20], [200, 770, 1038, 580, 112], [100, 460, 744, 512, 128]]
def vRP : Poly := [[50, 165, 150, 40], [100, 345, 342, 104], [50, 180, 192, 64]]
def sxRP : Poly := [[250, 1025, 1410, 800, 160], [500, 2175, 3270, 2080, 480], [250, 1150, 1860, 1280, 320]]
def syRP : Poly := [[250, 1000, 1350, 740, 140], [500, 2150, 3150, 1900, 400], [250, 1150, 1860, 1280, 320]]
def gNumP : Poly := [[1]]
def gDenP : Poly := [[1000, 4800, 8450, 6950, 2700, 400], [3000, 15000, 27930, 24630, 10380, 1680], [3000, 15600, 30600, 28752, 13056, 2304], [1000, 5400, 11120, 11072, 5376, 1024]]

def rAC (x y : ℝ) : ℝ := val x y rP
def uRAC (x y : ℝ) : ℝ := val x y uRP
def vRAC (x y : ℝ) : ℝ := val x y vRP
def sxRAC (x y : ℝ) : ℝ := val x y sxRP
def syRAC (x y : ℝ) : ℝ := val x y syRP
def gNumAC : ℝ := 1
def gDenAC (x y : ℝ) : ℝ := val x y gDenP
def gScaleAC (x y : ℝ) : ℝ := gNumAC / gDenAC x y

private theorem rP_nn : nn rP = true := by decide +kernel
private theorem rP_pos_b : anyPos rP = true := by decide +kernel
private theorem gDenP_nn : nn gDenP = true := by decide +kernel
private theorem gDenP_pos_b : anyPos gDenP = true := by decide +kernel
private theorem uRP_nn : nn uRP = true := by decide +kernel
private theorem uRP_pos_b : anyPos uRP = true := by decide +kernel
private theorem vRP_nn : nn vRP = true := by decide +kernel
private theorem vRP_pos_b : anyPos vRP = true := by decide +kernel
private theorem r_sub_uR_nn : nn (subP rP uRP) = true := by decide +kernel
private theorem r_sub_uR_pos_b : anyPos (subP rP uRP) = true := by decide +kernel
lemma rAC_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < rAC x y := val_pos_of_anyPos hx hy rP rP_nn rP_pos_b
lemma gDenAC_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < gDenAC x y := val_pos_of_anyPos hx hy gDenP gDenP_nn gDenP_pos_b
lemma gScaleAC_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < gScaleAC x y := div_pos one_pos (gDenAC_pos hx hy)

def uAC (x y : ℝ) : ℝ := (2 * y ^ 2 + 8 * y + 5 + x * ((2 * y + 1) * (4 * y + 5))) / ((1 + x) * ((2 * y + 1) * (4 * y + 5)))
def vAC (y : ℝ) : ℝ := 1 / (2 * (1 + y))
lemma uAC_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < uAC x y := by unfold uAC; positivity
lemma uAC_lt_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : uAC x y < 1 := by
  unfold uAC; rw [div_lt_one (by positivity)]; nlinarith [sq_nonneg y]
lemma vAC_pos {y : ℝ} (hy : 0 < y) : 0 < vAC y := by unfold vAC; positivity
lemma vAC_lt_half {y : ℝ} (hy : 0 < y) : vAC y < 1 / 2 := by
  unfold vAC; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
lemma vAC_lt_uAC {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : vAC y < uAC x y := by
  unfold vAC uAC; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg y, mul_pos hx hy, mul_pos hx (sq_pos_of_pos hy)]
private theorem uAC_div_ok : Bi.eq (times [[5, 8, 2], [5, 14, 8]] rP) (times [[5, 14, 8], [5, 14, 8]] uRP) = true := by decide +kernel
private theorem vAC_div_ok : Bi.eq rP (times [[2, 2]] vRP) = true := by decide +kernel
private lemma uAC_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : uAC x y = uRAC x y / rAC x y := by
  have h := Bi.verified _ _ uAC_div_ok x y
  have h1 : val x y [[5, 8, 2], [5, 14, 8]] = 2 * y ^ 2 + 8 * y + 5 + x * ((2 * y + 1) * (4 * y + 5)) := by simp [val, atR]; ring
  have h2 : val x y [[5, 14, 8], [5, 14, 8]] = (1 + x) * ((2 * y + 1) * (4 * y + 5)) := by simp [val, atR]; ring
  rw [times_apply, times_apply, h1, h2] at h
  have hr : val x y rP ≠ 0 := (rAC_pos hx hy).ne'; have hd : (1 + x) * ((2 * y + 1) * (4 * y + 5)) ≠ 0 := by positivity
  unfold uAC uRAC rAC; rw [div_eq_div_iff hd hr]; linear_combination h
private lemma vAC_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : vAC y = vRAC x y / rAC x y := by
  have h := Bi.verified _ _ vAC_div_ok x y
  have h1 : val x y [[2, 2]] = 2 * (1 + y) := by simp [val, atR]; ring
  rw [times_apply, h1] at h
  have hr : val x y rP ≠ 0 := (rAC_pos hx hy).ne'; have hd : 2 * (1 + y) ≠ 0 := by positivity
  unfold vAC vRAC rAC; rw [div_eq_div_iff hd hr]; linear_combination h
private theorem sxAC_ok : Bi.eq (scalePoly 3 (times sxRP (denPoly rP uRP vRP))) (scalePoly 5 (plus (times rP (denPoly rP uRP vRP)) (plus (times uRP (times rP rP)) (times (times vRP vRP) (subP rP uRP))))) = true := by decide +kernel
private theorem syAC_ok : Bi.eq (scalePoly 3 (times syRP (denPoly rP uRP vRP))) (scalePoly 5 (plus (times rP (denPoly rP uRP vRP)) (plus (times vRP (times rP rP)) (times (times uRP uRP) (subP rP vRP))))) = true := by decide +kernel
private lemma sxAC_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : sx (uAC x y) (vAC y) = sxRAC x y / rAC x y := by
  rw [uAC_eq_div hx hy, vAC_eq_div hx hy]
  exact sx_eq_div_of_poly rP uRP vRP sxRP (rAC_pos hx hy) (by change 0 < uRAC x y / rAC x y; rw [← uAC_eq_div hx hy]; exact uAC_pos hx hy) (by change uRAC x y / rAC x y < 1; rw [← uAC_eq_div hx hy]; exact uAC_lt_one hx hy) (by change 0 < vRAC x y / rAC x y; rw [← vAC_eq_div hx hy]; exact vAC_pos hy) (by change vRAC x y / rAC x y < 1; rw [← vAC_eq_div hx hy]; exact (vAC_lt_half hy).trans (by norm_num)) sxAC_ok
private lemma syAC_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : sy (uAC x y) (vAC y) = syRAC x y / rAC x y := by
  rw [uAC_eq_div hx hy, vAC_eq_div hx hy]
  exact sy_eq_div_of_poly rP uRP vRP syRP (rAC_pos hx hy) (by change 0 < uRAC x y / rAC x y; rw [← uAC_eq_div hx hy]; exact uAC_pos hx hy) (by change uRAC x y / rAC x y < 1; rw [← uAC_eq_div hx hy]; exact uAC_lt_one hx hy) (by change 0 < vRAC x y / rAC x y; rw [← vAC_eq_div hx hy]; exact vAC_pos hy) (by change vRAC x y / rAC x y < 1; rw [← vAC_eq_div hx hy]; exact (vAC_lt_half hy).trans (by norm_num)) syAC_ok
private theorem sx_ge_AC_nn : nn (subP (subP sxRP (scalePoly 2 rP)) vRP) = true := by decide +kernel
lemma sx_ge_AC {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 2 + vAC y ≤ sx (uAC x y) (vAC y) := by
  rw [sxAC_eq_div hx hy, vAC_eq_div hx hy]
  have hr := rAC_pos hx hy
  have hnn := Bi.nonneg _ sx_ge_AC_nn hx.le hy.le
  simp only [val_subP, val_scalePoly, Int.cast_ofNat] at hnn
  change 0 ≤ sxRAC x y - 2 * rAC x y - vRAC x y at hnn
  rw [le_div_iff₀ hr]; nlinarith [div_mul_cancel₀ (vRAC x y) hr.ne']

def pt (x y : ℝ) : Fin 7 → E
  | 0 => O
  | 1 => B 1
  | 2 => C 1 (uAC x y)
  | 3 => D 1 (vAC y)
  | 4 => E₀ 1
  | 5 => xy (sx (uAC x y) (vAC y) - 2) (sy (uAC x y) (vAC y) - 1 - uAC x y)
  | 6 => xy (sx (uAC x y) (vAC y) - 2 - vAC y) (sy (uAC x y) (vAC y) - 1 - uAC x y)

def triA (t : Fin 28) : Fin 7 := match t.1 with
  | 0 => ⟨0, of_decide_eq_true rfl⟩
  | 1 => ⟨0, of_decide_eq_true rfl⟩
  | 2 => ⟨0, of_decide_eq_true rfl⟩
  | 3 => ⟨0, of_decide_eq_true rfl⟩
  | 4 => ⟨0, of_decide_eq_true rfl⟩
  | 5 => ⟨0, of_decide_eq_true rfl⟩
  | 6 => ⟨0, of_decide_eq_true rfl⟩
  | 7 => ⟨0, of_decide_eq_true rfl⟩
  | 8 => ⟨0, of_decide_eq_true rfl⟩
  | 9 => ⟨0, of_decide_eq_true rfl⟩
  | 10 => ⟨0, of_decide_eq_true rfl⟩
  | 11 => ⟨0, of_decide_eq_true rfl⟩
  | 12 => ⟨0, of_decide_eq_true rfl⟩
  | 13 => ⟨0, of_decide_eq_true rfl⟩
  | 14 => ⟨1, of_decide_eq_true rfl⟩
  | 15 => ⟨1, of_decide_eq_true rfl⟩
  | 16 => ⟨1, of_decide_eq_true rfl⟩
  | 17 => ⟨1, of_decide_eq_true rfl⟩
  | 18 => ⟨1, of_decide_eq_true rfl⟩
  | 19 => ⟨1, of_decide_eq_true rfl⟩
  | 20 => ⟨1, of_decide_eq_true rfl⟩
  | 21 => ⟨1, of_decide_eq_true rfl⟩
  | 22 => ⟨2, of_decide_eq_true rfl⟩
  | 23 => ⟨2, of_decide_eq_true rfl⟩
  | 24 => ⟨2, of_decide_eq_true rfl⟩
  | 25 => ⟨2, of_decide_eq_true rfl⟩
  | 26 => ⟨3, of_decide_eq_true rfl⟩
  | _ => ⟨4, of_decide_eq_true rfl⟩
def triB (t : Fin 28) : Fin 7 := match t.1 with
  | 0 => ⟨1, of_decide_eq_true rfl⟩
  | 1 => ⟨1, of_decide_eq_true rfl⟩
  | 2 => ⟨1, of_decide_eq_true rfl⟩
  | 3 => ⟨1, of_decide_eq_true rfl⟩
  | 4 => ⟨1, of_decide_eq_true rfl⟩
  | 5 => ⟨2, of_decide_eq_true rfl⟩
  | 6 => ⟨2, of_decide_eq_true rfl⟩
  | 7 => ⟨2, of_decide_eq_true rfl⟩
  | 8 => ⟨2, of_decide_eq_true rfl⟩
  | 9 => ⟨3, of_decide_eq_true rfl⟩
  | 10 => ⟨3, of_decide_eq_true rfl⟩
  | 11 => ⟨4, of_decide_eq_true rfl⟩
  | 12 => ⟨4, of_decide_eq_true rfl⟩
  | 13 => ⟨5, of_decide_eq_true rfl⟩
  | 14 => ⟨2, of_decide_eq_true rfl⟩
  | 15 => ⟨2, of_decide_eq_true rfl⟩
  | 16 => ⟨2, of_decide_eq_true rfl⟩
  | 17 => ⟨2, of_decide_eq_true rfl⟩
  | 18 => ⟨3, of_decide_eq_true rfl⟩
  | 19 => ⟨3, of_decide_eq_true rfl⟩
  | 20 => ⟨4, of_decide_eq_true rfl⟩
  | 21 => ⟨5, of_decide_eq_true rfl⟩
  | 22 => ⟨3, of_decide_eq_true rfl⟩
  | 23 => ⟨3, of_decide_eq_true rfl⟩
  | 24 => ⟨4, of_decide_eq_true rfl⟩
  | 25 => ⟨4, of_decide_eq_true rfl⟩
  | 26 => ⟨4, of_decide_eq_true rfl⟩
  | _ => ⟨5, of_decide_eq_true rfl⟩
def triC (t : Fin 28) : Fin 7 := match t.1 with
  | 0 => ⟨2, of_decide_eq_true rfl⟩
  | 1 => ⟨3, of_decide_eq_true rfl⟩
  | 2 => ⟨4, of_decide_eq_true rfl⟩
  | 3 => ⟨5, of_decide_eq_true rfl⟩
  | 4 => ⟨6, of_decide_eq_true rfl⟩
  | 5 => ⟨3, of_decide_eq_true rfl⟩
  | 6 => ⟨4, of_decide_eq_true rfl⟩
  | 7 => ⟨5, of_decide_eq_true rfl⟩
  | 8 => ⟨6, of_decide_eq_true rfl⟩
  | 9 => ⟨4, of_decide_eq_true rfl⟩
  | 10 => ⟨5, of_decide_eq_true rfl⟩
  | 11 => ⟨5, of_decide_eq_true rfl⟩
  | 12 => ⟨6, of_decide_eq_true rfl⟩
  | 13 => ⟨6, of_decide_eq_true rfl⟩
  | 14 => ⟨3, of_decide_eq_true rfl⟩
  | 15 => ⟨4, of_decide_eq_true rfl⟩
  | 16 => ⟨5, of_decide_eq_true rfl⟩
  | 17 => ⟨6, of_decide_eq_true rfl⟩
  | 18 => ⟨4, of_decide_eq_true rfl⟩
  | 19 => ⟨5, of_decide_eq_true rfl⟩
  | 20 => ⟨5, of_decide_eq_true rfl⟩
  | 21 => ⟨6, of_decide_eq_true rfl⟩
  | 22 => ⟨4, of_decide_eq_true rfl⟩
  | 23 => ⟨5, of_decide_eq_true rfl⟩
  | 24 => ⟨5, of_decide_eq_true rfl⟩
  | 25 => ⟨6, of_decide_eq_true rfl⟩
  | 26 => ⟨5, of_decide_eq_true rfl⟩
  | _ => ⟨6, of_decide_eq_true rfl⟩
def triPts (x y : ℝ) (t : Fin 28) : E × E × E := (pt x y (triA t), pt x y (triB t), pt x y (triC t))


def pX (k : Fin 7) : Poly := match k.1 with
  | 0 => []
  | 1 => [[100, 430, 630, 380, 80], [200, 890, 1374, 892, 208], [100, 460, 744, 512, 128]]
  | 2 => [[100, 430, 630, 380, 80], [200, 890, 1374, 892, 208], [100, 460, 744, 512, 128]]
  | 3 => [[50, 165, 150, 40], [100, 345, 342, 104], [50, 180, 192, 64]]
  | 4 => []
  | 5 => [[50, 165, 150, 40], [100, 395, 522, 296, 64], [50, 230, 372, 256, 64]]
  | _ => [[], [0, 50, 180, 192, 64], [0, 50, 180, 192, 64]]
def pY (k : Fin 7) : Poly := match k.1 with
  | 0 => []
  | 1 => []
  | 2 => [[100, 310, 330, 140, 20], [200, 770, 1038, 580, 112], [100, 460, 744, 512, 128]]
  | 3 => [[100, 430, 630, 380, 80], [200, 890, 1374, 892, 208], [100, 460, 744, 512, 128]]
  | 4 => [[100, 430, 630, 380, 80], [200, 890, 1374, 892, 208], [100, 460, 744, 512, 128]]
  | 5 => [[50, 260, 390, 220, 40], [100, 490, 738, 428, 80], [50, 230, 372, 256, 64]]
  | _ => [[50, 260, 390, 220, 40], [100, 490, 738, 428, 80], [50, 230, 372, 256, 64]]
def detP (a b c : Fin 7) : Poly :=
  subP (times (subP (pX b) (pX a)) (subP (pY c) (pY a)))
    (times (subP (pY b) (pY a)) (subP (pX c) (pX a)))
def qFacP : Poly := [[10, 38, 44, 16], [10, 38, 44, 16]]
theorem rSq_ok : Bi.eq (times gNumP (times rP rP)) (times qFacP gDenP) = true := by decide +kernel
theorem det_poly_ok : ∀ t : Fin 28,
    Bi.eq (detP (triA t) (triB t) (triC t)) (times qFacP (scalePoly (sgn t) (DPoly t))) = true := by decide +kernel


private lemma r_eq_val (x y : ℝ) : val x y rP = rAC x y := rfl
private lemma gNum_eq_val (x y : ℝ) : val x y gNumP = gNumAC := by simp [gNumP, gNumAC, val, atR]
private lemma gDen_eq_val (x y : ℝ) : val x y gDenP = gDenAC x y := rfl
private def pXExpr (k : Fin 7) : Poly := match k.1 with
  | 0 => []
  | 1 => rP
  | 2 => rP
  | 3 => vRP
  | 4 => []
  | 5 => subP sxRP (scalePoly 2 rP)
  | _ => subP (subP sxRP (scalePoly 2 rP)) vRP
private def pYExpr (k : Fin 7) : Poly := match k.1 with
  | 0 => []
  | 1 => []
  | 2 => uRP
  | 3 => rP
  | 4 => rP
  | 5 => subP (subP syRP rP) uRP
  | _ => subP (subP syRP rP) uRP
private theorem pX_ok : ∀ k : Fin 7, Bi.eq (pX k) (pXExpr k) = true := by decide +kernel
private theorem pY_ok : ∀ k : Fin 7, Bi.eq (pY k) (pYExpr k) = true := by decide +kernel
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
private lemma pt_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : Fin 7) :
    pt x y k = xy (val x y (pX k) / rAC x y) (val x y (pY k) / rAC x y) := by
  have hr := (rAC_pos hx hy).ne'
  have hpx := Bi.verified _ _ (pX_ok k) x y
  have hpy := Bi.verified _ _ (pY_ok k) x y
  have hval_nil : val x y [] = 0 := rfl
  have hr' : val x y rP ≠ 0 := hr
  rw [hpx, hpy]
  fin_cases k
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAC_eq_div hx hy])
    all_goals (try rw [syAC_eq_div hx hy])
    all_goals (try rw [uAC_eq_div hx hy])
    all_goals (try rw [vAC_eq_div hx hy])
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAC, uRAC, vRAC, sxRAC, syRAC, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAC_eq_div hx hy])
    all_goals (try rw [syAC_eq_div hx hy])
    all_goals (try rw [uAC_eq_div hx hy])
    all_goals (try rw [vAC_eq_div hx hy])
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAC, uRAC, vRAC, sxRAC, syRAC, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAC_eq_div hx hy])
    all_goals (try rw [syAC_eq_div hx hy])
    all_goals (try rw [uAC_eq_div hx hy])
    all_goals (try rw [vAC_eq_div hx hy])
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAC, uRAC, vRAC, sxRAC, syRAC, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAC_eq_div hx hy])
    all_goals (try rw [syAC_eq_div hx hy])
    all_goals (try rw [uAC_eq_div hx hy])
    all_goals (try rw [vAC_eq_div hx hy])
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAC, uRAC, vRAC, sxRAC, syRAC, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAC_eq_div hx hy])
    all_goals (try rw [syAC_eq_div hx hy])
    all_goals (try rw [uAC_eq_div hx hy])
    all_goals (try rw [vAC_eq_div hx hy])
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAC, uRAC, vRAC, sxRAC, syRAC, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAC_eq_div hx hy])
    all_goals (try rw [syAC_eq_div hx hy])
    all_goals (try rw [uAC_eq_div hx hy])
    all_goals (try rw [vAC_eq_div hx hy])
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAC, uRAC, vRAC, sxRAC, syRAC, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAC_eq_div hx hy])
    all_goals (try rw [syAC_eq_div hx hy])
    all_goals (try rw [uAC_eq_div hx hy])
    all_goals (try rw [vAC_eq_div hx hy])
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAC, uRAC, vRAC, sxRAC, syRAC, Int.cast_ofNat]; try field_simp [hr']; try ring)

private lemma det_tri {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : Fin 28) :
    det (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 =
      gScaleAC x y * ((sgn t : ℝ) * val x y (DPoly t)) := by
  have h1 := Bi.verified _ _ (det_poly_ok t) x y
  have h2 := Bi.verified _ _ rSq_ok x y
  simp only [detP, times_apply, val_subP, val_scalePoly] at h1
  simp only [times_apply, gNum_eq_val, r_eq_val, gDen_eq_val] at h2
  have hr := (rAC_pos hx hy).ne'
  have hg := (gDenAC_pos hx hy).ne'
  dsimp only [triPts]
  rw [pt_eq hx hy, pt_eq hx hy, pt_eq hx hy, det_xy_div hr, gScaleAC]
  field_simp [hr, hg]
  rw [h1]; linear_combination -((sgn t : ℝ) * val x y (DPoly t)) * h2

private lemma D_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : Fin 28) : val x y (DPoly t) ≠ 0 :=
  (val_pos_of_anyPos hx hy (DPoly t) (D_nn t) (D_pos_b t)).ne'

private lemma sgn_pm (t : Fin 28) : sgn t = 1 ∨ sgn t = -1 := by fin_cases t <;> simp [sgn]

def triIdx (t : Fin 28) : Fin 7 × Fin 7 × Fin 7 := (triA t, triB t, triC t)

def xIdx (r : Fin 4) (i : Fin 5) : Fin 7 := match r.1, i.1 with
  | 0, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 0, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 0, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 0, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 0, 4 => ⟨5, of_decide_eq_true rfl⟩
  | 1, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 1, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 1, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 1, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 1, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 2, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 2, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 2, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 2, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 2, 4 => ⟨5, of_decide_eq_true rfl⟩
  | 3, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 3, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 3, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 3, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 3, 4 => ⟨5, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩

def yIdx (r : Fin 4) (i : Fin 5) : Fin 7 := match r.1, i.1 with
  | 0, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 0, 1 => ⟨5, of_decide_eq_true rfl⟩
  | 0, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 0, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 0, 4 => ⟨1, of_decide_eq_true rfl⟩
  | 1, 0 => ⟨6, of_decide_eq_true rfl⟩
  | 1, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 1, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 1, 3 => ⟨1, of_decide_eq_true rfl⟩
  | 1, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 2, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 2, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 2, 2 => ⟨5, of_decide_eq_true rfl⟩
  | 2, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 2, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 3, 0 => ⟨4, of_decide_eq_true rfl⟩
  | 3, 1 => ⟨5, of_decide_eq_true rfl⟩
  | 3, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 3, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 3, 4 => ⟨0, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩

def zIdx (r : Fin 4) (i : Fin 5) : Fin 7 := match r.1, i.1 with
  | 0, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 0, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 0, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 0, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 0, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 1, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 1, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 1, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 1, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 1, 4 => ⟨5, of_decide_eq_true rfl⟩
  | 2, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 2, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 2, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 2, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 2, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 3, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 3, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 3, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 3, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 3, 4 => ⟨6, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩

def Xblk (x y : ℝ) (r : Fin 4) (i : Fin 5) : E := pt x y (xIdx r i)
def Yblk (x y : ℝ) (r : Fin 4) (i : Fin 5) : E := pt x y (yIdx r i)
def Zblk (x y : ℝ) (r : Fin 4) (i : Fin 5) : E := pt x y (zIdx r i)

def baseCol0 : Fin 5 → Fin 7 := ![⟨0, of_decide_eq_true rfl⟩, ⟨1, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩]
def baseCol1 : Fin 5 → Fin 7 := ![⟨0, of_decide_eq_true rfl⟩, ⟨1, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]

def XblkWhich (r : Fin 4) : Bool := match r.1 with
  | 0 => true
  | 1 => false
  | 2 => true
  | _ => true
def XblkPerm (r : Fin 4) (i : Fin 5) : Fin 5 := match r.1, i.1 with
  | 0, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 0, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 0, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 0, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 0, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 1, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 1, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 1, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 1, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 1, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 2, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 2, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 2, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 2, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 2, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 3, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 3, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 3, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 3, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 3, 4 => ⟨4, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩
private theorem Xblk_perm_inj : ∀ r : Fin 4, ∀ i j : Fin 5, XblkPerm r i = XblkPerm r j → i = j := by decide +kernel
private theorem Xblk_perm_eq : ∀ r : Fin 4, ∀ i : Fin 5, xIdx r i = (if XblkWhich r then baseCol0 else baseCol1) (XblkPerm r i) := by decide +kernel
private lemma Xblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 4) :
    Xblk x y r ∈ Slice5 (uAC x y) (vAC y) := by
  have hbase := AC_valid (uAC_pos hx hy) (uAC_lt_one hx hy) (vAC_pos hy) (vAC_lt_uAC hx hy) (sx_ge_AC hx hy)
  have hb : (fun i => pt x y ((if XblkWhich r then baseCol0 else baseCol1) i)) ∈ Slice5 (uAC x y) (vAC y) := by
    cases hw : XblkWhich r <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · convert hbase.2 using 1; ext i; fin_cases i <;> rfl
    · convert hbase.1 using 1; ext i; fin_cases i <;> rfl
  exact slice5_of_perm (pt x y) _ (xIdx r) hb (XblkPerm r) (Xblk_perm_inj r) (Xblk_perm_eq r)

def YblkWhich (r : Fin 4) : Bool := match r.1 with
  | 0 => true
  | 1 => false
  | 2 => true
  | _ => true
def YblkPerm (r : Fin 4) (i : Fin 5) : Fin 5 := match r.1, i.1 with
  | 0, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 0, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 0, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 0, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 0, 4 => ⟨1, of_decide_eq_true rfl⟩
  | 1, 0 => ⟨4, of_decide_eq_true rfl⟩
  | 1, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 1, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 1, 3 => ⟨1, of_decide_eq_true rfl⟩
  | 1, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 2, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 2, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 2, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 2, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 2, 4 => ⟨3, of_decide_eq_true rfl⟩
  | 3, 0 => ⟨3, of_decide_eq_true rfl⟩
  | 3, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 3, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 3, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 3, 4 => ⟨0, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩
private theorem Yblk_perm_inj : ∀ r : Fin 4, ∀ i j : Fin 5, YblkPerm r i = YblkPerm r j → i = j := by decide +kernel
private theorem Yblk_perm_eq : ∀ r : Fin 4, ∀ i : Fin 5, yIdx r i = (if YblkWhich r then baseCol0 else baseCol1) (YblkPerm r i) := by decide +kernel
private lemma Yblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 4) :
    Yblk x y r ∈ Slice5 (uAC x y) (vAC y) := by
  have hbase := AC_valid (uAC_pos hx hy) (uAC_lt_one hx hy) (vAC_pos hy) (vAC_lt_uAC hx hy) (sx_ge_AC hx hy)
  have hb : (fun i => pt x y ((if YblkWhich r then baseCol0 else baseCol1) i)) ∈ Slice5 (uAC x y) (vAC y) := by
    cases hw : YblkWhich r <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · convert hbase.2 using 1; ext i; fin_cases i <;> rfl
    · convert hbase.1 using 1; ext i; fin_cases i <;> rfl
  exact slice5_of_perm (pt x y) _ (yIdx r) hb (YblkPerm r) (Yblk_perm_inj r) (Yblk_perm_eq r)

def ZblkWhich (r : Fin 4) : Bool := match r.1 with
  | 0 => false
  | 1 => true
  | 2 => false
  | _ => false
def ZblkPerm (r : Fin 4) (i : Fin 5) : Fin 5 := match r.1, i.1 with
  | 0, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 0, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 0, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 0, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 0, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 1, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 1, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 1, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 1, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 1, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 2, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 2, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 2, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 2, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 2, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 3, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 3, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 3, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 3, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 3, 4 => ⟨4, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩
private theorem Zblk_perm_inj : ∀ r : Fin 4, ∀ i j : Fin 5, ZblkPerm r i = ZblkPerm r j → i = j := by decide +kernel
private theorem Zblk_perm_eq : ∀ r : Fin 4, ∀ i : Fin 5, zIdx r i = (if ZblkWhich r then baseCol0 else baseCol1) (ZblkPerm r i) := by decide +kernel
private lemma Zblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 4) :
    Zblk x y r ∈ Slice5 (uAC x y) (vAC y) := by
  have hbase := AC_valid (uAC_pos hx hy) (uAC_lt_one hx hy) (vAC_pos hy) (vAC_lt_uAC hx hy) (sx_ge_AC hx hy)
  have hb : (fun i => pt x y ((if ZblkWhich r then baseCol0 else baseCol1) i)) ∈ Slice5 (uAC x y) (vAC y) := by
    cases hw : ZblkWhich r <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · convert hbase.2 using 1; ext i; fin_cases i <;> rfl
    · convert hbase.1 using 1; ext i; fin_cases i <;> rfl
  exact slice5_of_perm (pt x y) _ (zIdx r) hb (ZblkPerm r) (Zblk_perm_inj r) (Zblk_perm_eq r)

private lemma det_tri_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : Fin 28) :
    det (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 ≠ 0 := by
  rw [det_tri hx hy t]
  have hg := (gScaleAC_pos hx hy).ne'
  have hs : (sgn t : ℝ) ≠ 0 := by rcases sgn_pm t with h | h <;> simp [h]
  exact mul_ne_zero hg (mul_ne_zero hs (D_ne hx hy t))

private theorem slot_perm_ok : ∀ (r : Fin 4) (i j : Fin 5), (match slot r i j with | none => true | some t => isPerm3 (triIdx t) (xIdx r i, yIdx r i, zIdx r j)) = true := by decide +kernel

private lemma det_slot_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 4) (i j : Fin 5) (t : Fin 28)
    (hs : slot r i j = some t) : det (Xblk x y r i) (Yblk x y r i) (Zblk x y r j) ≠ 0 := by
  have hp := slot_perm_ok r i j; rw [hs] at hp
  exact det_ne_of_isPerm3 (pt x y) hp (det_tri_ne hx hy t)

private lemma circ_slot_eq {x y : ℝ} (r : Fin 4) (i j : Fin 5) (t : Fin 28)
    (hs : slot r i j = some t) (F : E → E → ℝ) (hF : PathLaw F) :
    circulation F (Xblk x y r i) (Yblk x y r i) (Zblk x y r j) /
      det (Xblk x y r i) (Yblk x y r i) (Zblk x y r j) =
    circulation F (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 /
      det (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 := by
  have hp := slot_perm_ok r i j; rw [hs] at hp
  exact circ_div_det_of_isPerm3 (pt x y) hp F hF

def edgeArr (e : Fin 20) : Fin 7 × Fin 7 := match e.1 with
  | 0 => (⟨0, of_decide_eq_true rfl⟩, ⟨1, of_decide_eq_true rfl⟩)
  | 1 => (⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩)
  | 2 => (⟨0, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩)
  | 3 => (⟨0, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩)
  | 4 => (⟨0, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 5 => (⟨0, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 6 => (⟨1, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩)
  | 7 => (⟨1, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩)
  | 8 => (⟨1, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩)
  | 9 => (⟨1, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 10 => (⟨1, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 11 => (⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩)
  | 12 => (⟨2, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩)
  | 13 => (⟨2, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 14 => (⟨2, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 15 => (⟨3, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩)
  | 16 => (⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 17 => (⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 18 => (⟨4, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | _ => (⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)

def usedPair (u v : Fin 7) : Bool := match u.1, v.1 with
  | 0, 1 => true
  | 1, 0 => true
  | 0, 2 => true
  | 2, 0 => true
  | 0, 3 => true
  | 3, 0 => true
  | 0, 4 => true
  | 4, 0 => true
  | 0, 5 => true
  | 5, 0 => true
  | 0, 6 => true
  | 6, 0 => true
  | 1, 2 => true
  | 2, 1 => true
  | 1, 3 => true
  | 3, 1 => true
  | 1, 4 => true
  | 4, 1 => true
  | 1, 5 => true
  | 5, 1 => true
  | 1, 6 => true
  | 6, 1 => true
  | 2, 3 => true
  | 3, 2 => true
  | 2, 4 => true
  | 4, 2 => true
  | 2, 5 => true
  | 5, 2 => true
  | 2, 6 => true
  | 6, 2 => true
  | 3, 4 => true
  | 4, 3 => true
  | 3, 5 => true
  | 5, 3 => true
  | 4, 5 => true
  | 5, 4 => true
  | 4, 6 => true
  | 6, 4 => true
  | 5, 6 => true
  | 6, 5 => true
  | _, _ => false

def directEdge (u v : Fin 7) : Option (Fin 20) := match u.1, v.1 with
  | 0, 1 => some ⟨0, of_decide_eq_true rfl⟩
  | 0, 2 => some ⟨1, of_decide_eq_true rfl⟩
  | 0, 3 => some ⟨2, of_decide_eq_true rfl⟩
  | 0, 4 => some ⟨3, of_decide_eq_true rfl⟩
  | 0, 5 => some ⟨4, of_decide_eq_true rfl⟩
  | 0, 6 => some ⟨5, of_decide_eq_true rfl⟩
  | 1, 2 => some ⟨6, of_decide_eq_true rfl⟩
  | 1, 3 => some ⟨7, of_decide_eq_true rfl⟩
  | 1, 4 => some ⟨8, of_decide_eq_true rfl⟩
  | 1, 5 => some ⟨9, of_decide_eq_true rfl⟩
  | 1, 6 => some ⟨10, of_decide_eq_true rfl⟩
  | 2, 3 => some ⟨11, of_decide_eq_true rfl⟩
  | 2, 4 => some ⟨12, of_decide_eq_true rfl⟩
  | 2, 5 => some ⟨13, of_decide_eq_true rfl⟩
  | 2, 6 => some ⟨14, of_decide_eq_true rfl⟩
  | 3, 4 => some ⟨15, of_decide_eq_true rfl⟩
  | 3, 5 => some ⟨16, of_decide_eq_true rfl⟩
  | 4, 5 => some ⟨17, of_decide_eq_true rfl⟩
  | 4, 6 => some ⟨18, of_decide_eq_true rfl⟩
  | 5, 6 => some ⟨19, of_decide_eq_true rfl⟩
  | _, _ => none

def segInc (u v : Fin 7) (e : Fin 20) : ℤ :=
  match directEdge u v with
  | some e0 => if e = e0 then 1 else 0
  | none => match directEdge v u with
    | some e0 => if e = e0 then -1 else 0
    | none => match u.1, v.1 with
      | _, _ => 0

def edgeTerms (e : Fin 20) : List (Fin 28 × ℤ) := match e.1 with
  | 0 => [(⟨0, of_decide_eq_true rfl⟩, 1), (⟨1, of_decide_eq_true rfl⟩, 1), (⟨2, of_decide_eq_true rfl⟩, 1), (⟨3, of_decide_eq_true rfl⟩, 1), (⟨4, of_decide_eq_true rfl⟩, 1)]
  | 1 => [(⟨0, of_decide_eq_true rfl⟩, -1), (⟨5, of_decide_eq_true rfl⟩, 1), (⟨6, of_decide_eq_true rfl⟩, 1), (⟨7, of_decide_eq_true rfl⟩, 1), (⟨8, of_decide_eq_true rfl⟩, 1)]
  | 2 => [(⟨1, of_decide_eq_true rfl⟩, -1), (⟨5, of_decide_eq_true rfl⟩, -1), (⟨9, of_decide_eq_true rfl⟩, 1), (⟨10, of_decide_eq_true rfl⟩, -1)]
  | 3 => [(⟨2, of_decide_eq_true rfl⟩, -1), (⟨6, of_decide_eq_true rfl⟩, -1), (⟨9, of_decide_eq_true rfl⟩, -1), (⟨11, of_decide_eq_true rfl⟩, -1), (⟨12, of_decide_eq_true rfl⟩, -1)]
  | 4 => [(⟨3, of_decide_eq_true rfl⟩, -1), (⟨7, of_decide_eq_true rfl⟩, -1), (⟨10, of_decide_eq_true rfl⟩, 1), (⟨11, of_decide_eq_true rfl⟩, 1), (⟨13, of_decide_eq_true rfl⟩, 1)]
  | 5 => [(⟨4, of_decide_eq_true rfl⟩, -1), (⟨8, of_decide_eq_true rfl⟩, -1), (⟨12, of_decide_eq_true rfl⟩, 1), (⟨13, of_decide_eq_true rfl⟩, -1)]
  | 6 => [(⟨0, of_decide_eq_true rfl⟩, 1), (⟨14, of_decide_eq_true rfl⟩, 1), (⟨15, of_decide_eq_true rfl⟩, 1), (⟨16, of_decide_eq_true rfl⟩, 1), (⟨17, of_decide_eq_true rfl⟩, 1)]
  | 7 => [(⟨1, of_decide_eq_true rfl⟩, 1), (⟨14, of_decide_eq_true rfl⟩, -1), (⟨18, of_decide_eq_true rfl⟩, 1), (⟨19, of_decide_eq_true rfl⟩, 1)]
  | 8 => [(⟨2, of_decide_eq_true rfl⟩, 1), (⟨15, of_decide_eq_true rfl⟩, -1), (⟨18, of_decide_eq_true rfl⟩, -1), (⟨20, of_decide_eq_true rfl⟩, 1)]
  | 9 => [(⟨3, of_decide_eq_true rfl⟩, 1), (⟨16, of_decide_eq_true rfl⟩, -1), (⟨19, of_decide_eq_true rfl⟩, -1), (⟨20, of_decide_eq_true rfl⟩, -1), (⟨21, of_decide_eq_true rfl⟩, 1)]
  | 10 => [(⟨4, of_decide_eq_true rfl⟩, 1), (⟨17, of_decide_eq_true rfl⟩, -1), (⟨21, of_decide_eq_true rfl⟩, -1)]
  | 11 => [(⟨5, of_decide_eq_true rfl⟩, 1), (⟨14, of_decide_eq_true rfl⟩, 1), (⟨22, of_decide_eq_true rfl⟩, 1), (⟨23, of_decide_eq_true rfl⟩, 1)]
  | 12 => [(⟨6, of_decide_eq_true rfl⟩, 1), (⟨15, of_decide_eq_true rfl⟩, 1), (⟨22, of_decide_eq_true rfl⟩, -1), (⟨24, of_decide_eq_true rfl⟩, 1), (⟨25, of_decide_eq_true rfl⟩, 1)]
  | 13 => [(⟨7, of_decide_eq_true rfl⟩, 1), (⟨16, of_decide_eq_true rfl⟩, 1), (⟨23, of_decide_eq_true rfl⟩, -1), (⟨24, of_decide_eq_true rfl⟩, -1)]
  | 14 => [(⟨8, of_decide_eq_true rfl⟩, 1), (⟨17, of_decide_eq_true rfl⟩, 1), (⟨25, of_decide_eq_true rfl⟩, -1)]
  | 15 => [(⟨9, of_decide_eq_true rfl⟩, 1), (⟨18, of_decide_eq_true rfl⟩, 1), (⟨22, of_decide_eq_true rfl⟩, 1), (⟨26, of_decide_eq_true rfl⟩, 1)]
  | 16 => [(⟨10, of_decide_eq_true rfl⟩, -1), (⟨19, of_decide_eq_true rfl⟩, 1), (⟨23, of_decide_eq_true rfl⟩, 1), (⟨26, of_decide_eq_true rfl⟩, -1)]
  | 17 => [(⟨11, of_decide_eq_true rfl⟩, -1), (⟨20, of_decide_eq_true rfl⟩, 1), (⟨24, of_decide_eq_true rfl⟩, 1), (⟨26, of_decide_eq_true rfl⟩, 1), (⟨27, of_decide_eq_true rfl⟩, -1)]
  | 18 => [(⟨12, of_decide_eq_true rfl⟩, -1), (⟨25, of_decide_eq_true rfl⟩, 1), (⟨27, of_decide_eq_true rfl⟩, 1)]
  | _ => [(⟨13, of_decide_eq_true rfl⟩, 1), (⟨21, of_decide_eq_true rfl⟩, 1), (⟨27, of_decide_eq_true rfl⟩, -1)]

def bDir (e : Fin 20) : ℤ := match e.1 with
  | 0 => 5
  | 3 => -5
  | 6 => 5
  | 11 => 5
  | 15 => 5
  | _ => 0

def bdryList : List (Fin 20 × ℤ) := [(⟨0, of_decide_eq_true rfl⟩, 5), (⟨3, of_decide_eq_true rfl⟩, -5), (⟨6, of_decide_eq_true rfl⟩, 5), (⟨11, of_decide_eq_true rfl⟩, 5), (⟨15, of_decide_eq_true rfl⟩, 5)]

private theorem used_sym : ∀ u v : Fin 7, usedPair v u = usedPair u v := by decide +kernel
private theorem used_tri : ∀ t : Fin 28, usedPair (triIdx t).1 (triIdx t).2.1 = true ∧ usedPair (triIdx t).2.1 (triIdx t).2.2 = true ∧ usedPair (triIdx t).2.2 (triIdx t).1 = true := by decide +kernel
private theorem seg_diag : ∀ (u : Fin 7) (e : Fin 20), segInc u u e = 0 := by decide +kernel
private theorem seg_skew : ∀ (u v : Fin 7) (e : Fin 20), segInc v u e = -segInc u v e := by decide +kernel
private theorem direct_ok : ∀ (u v : Fin 7), (match directEdge u v with | none => true | some e0 => decide (edgeArr e0 = (u, v))) = true := by decide +kernel
private theorem tri_inc_ok : ∀ (t : Fin 28) (e : Fin 20), listWeight (edgeTerms e) t = sgn t * (segInc (triIdx t).1 (triIdx t).2.1 e + segInc (triIdx t).2.1 (triIdx t).2.2 e + segInc (triIdx t).2.2 (triIdx t).1 e) := by decide +kernel
private theorem bdry_list_ok : ∀ e : Fin 20, bDir e = listWeight bdryList e := by decide +kernel

set_option linter.unusedSimpArgs false in
private lemma edge_balance (x y : ℝ) (F : E → E → ℝ) (hF : PathLaw F) :
    ∑ t : Fin 28, (sgn t : ℝ) * val x y (CPoly t) *
        circulation F (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 =
      (5 : ℝ) * val x y WPoly * boundary F O (B 1) (C 1 (uAC x y)) (D 1 (vAC y)) (E₀ 1) := by
  have hskew : ∀ a b, F b a = -F a b := fun a b => by linarith only [hF.1 a b]
  have hval_nil : val x y [] = 0 := rfl
  let edgeF : Fin 20 → ℝ := fun e => F (pt x y (edgeArr e).1) (pt x y (edgeArr e).2)
  have hseg : ∀ u v : Fin 7, usedPair u v = true → F (pt x y u) (pt x y v) = ∑ e : Fin 20, (segInc u v e : ℝ) * edgeF e := by
    refine hseg_of_sym (pt x y) edgeF segInc usedPair F hF used_sym seg_diag seg_skew fun u v huv hused => ?_
    cases hd : directEdge u v with
    | some e0 =>
      have hde := direct_ok u v; rw [hd] at hde
      have he_eq : edgeArr e0 = (u, v) := of_decide_eq_true hde
      rw [sum_single_edge edgeF e0 (segInc u v) (fun e => by simp [segInc, hd])]
      dsimp only [edgeF]; rw [he_eq]
    | none =>
      exfalso; revert u v huv hused hd; decide +kernel
  have hedge : ∀ e : Fin 20, ((edgeTerms e).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir e : ℝ) * val x y WPoly := by
    intro e; fin_cases e
    · have h := Bi.verified _ _ edge_ok_0 x y
      rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
      simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
      linarith only [h]
    · have h := Bi.verified _ _ edge_ok_1 x y
      rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
      simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
      linarith only [h]
    · have h := Bi.verified _ _ edge_ok_2 x y
      rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
      simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
      linarith only [h]
    · have h := Bi.verified _ _ edge_ok_3 x y
      rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
      simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
      linarith only [h]
    · have h := Bi.verified _ _ edge_ok_4 x y
      rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
      simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
      linarith only [h]
    · have h := Bi.verified _ _ edge_ok_5 x y
      rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
      simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
      linarith only [h]
    · have h := Bi.verified _ _ edge_ok_6 x y
      rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
      simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
      linarith only [h]
    · have h := Bi.verified _ _ edge_ok_7 x y
      rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
      simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
      linarith only [h]
    · have h := Bi.verified _ _ edge_ok_8 x y
      rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
      simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
      linarith only [h]
    · have h := Bi.verified _ _ edge_ok_9 x y
      rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
      simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
      linarith only [h]
    · have h := Bi.verified _ _ edge_ok_10 x y
      rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
      simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
      linarith only [h]
    · have h := Bi.verified _ _ edge_ok_11 x y
      rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
      simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
      linarith only [h]
    · have h := Bi.verified _ _ edge_ok_12 x y
      rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
      simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
      linarith only [h]
    · have h := Bi.verified _ _ edge_ok_13 x y
      rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
      simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
      linarith only [h]
    · have h := Bi.verified _ _ edge_ok_14 x y
      rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
      simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
      linarith only [h]
    · have h := Bi.verified _ _ edge_ok_15 x y
      rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
      simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
      linarith only [h]
    · have h := Bi.verified _ _ edge_ok_16 x y
      rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
      simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
      linarith only [h]
    · have h := Bi.verified _ _ edge_ok_17 x y
      rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
      simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
      linarith only [h]
    · have h := Bi.verified _ _ edge_ok_18 x y
      rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
      simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
      linarith only [h]
    · have h := Bi.verified _ _ edge_ok_19 x y
      rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
      simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
      linarith only [h]
  have hbdry : ∑ e : Fin 20, (bDir e : ℝ) * edgeF e = (5 : ℝ) * boundary F (pt x y 0) (pt x y 1) (pt x y 2) (pt x y 3) (pt x y 4) := by
    rw [sum_eq_list_sum edgeF bDir bdryList bdry_list_ok]
    simp only [bdryList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeF, edgeArr, boundary, add_zero, Int.cast_ofNat, Int.cast_neg]
    have s40 := hskew (pt x y 0) (pt x y 4); dsimp only [pt] at s40 ⊢; linarith only [s40]
  change ∑ t : Fin 28, (sgn t : ℝ) * val x y (CPoly t) *
      circulation F (pt x y (triIdx t).1) (pt x y (triIdx t).2.1) (pt x y (triIdx t).2.2) =
    (5 : ℝ) * val x y WPoly * boundary F (pt x y 0) (pt x y 1) (pt x y 2) (pt x y 3) (pt x y 4)
  exact edge_balance_fast (pt x y) triIdx sgn CPoly WPoly edgeF _ segInc usedPair edgeTerms bDir F used_tri hseg tri_inc_ok hedge hbdry

theorem ac_open {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Published (Skew.beveled 1 (uAC x y) (vAC y)) 5 := by
  have hsz := bevel_size (uAC_pos hx hy) (uAC_lt_one hx hy) (vAC_pos hy) ((vAC_lt_half hy).trans (by norm_num))
  exact published_of_shared hsz.pent hsz.order.cycle hx.le hy.le (gScaleAC_pos hx hy)
    (Xblk x y) (Yblk x y) (Zblk x y) (Xblk_mem hx hy) (Yblk_mem hx hy) (Zblk_mem hx hy)
    MPoly TrPoly M_nn M_row M_col (triPts x y) sgn sgn_pm DPoly CPoly
    (det_tri hx hy) (D_ne hx hy) slot slot_none_zero (det_slot_ne hx hy)
    circ_slot_eq agg_ok WPoly (val_pos_of_anyPos hx hy WPoly W_nn W_pos_b) (edge_balance x y)

private lemma sx_sub_two_add_v_mul {u v : ℝ} (hD : denUV u v ≠ 0) :
    3 * denUV u v * (sx u v - (2 + v)) = u * (1 - v) * (4 + 2 * v) - (1 + 4 * v - 2 * v ^ 2) := by
  rw [sx, fx]; field_simp [hD]; unfold denUV; ring

theorem five_ac_open {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v)
    (hv_half : v < 1 / 2) (hlo : 2 + v < sx u v) :
    Published (Skew.beveled 1 u v) 5 := by
  have hD := denUV_pos hu hu1 hv (hv_half.trans (by norm_num))
  let y : ℝ := 1 / (2 * v) - 1
  have hy : 0 < y := by dsimp [y]; rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith
  have hv_eq : vAC y = v := by unfold vAC; dsimp [y]; field_simp [hv.ne']; ring
  let u2 : ℝ := (2 * y ^ 2 + 8 * y + 5) / ((2 * y + 1) * (4 * y + 5))
  have hu2_lt : u2 < u := by
    have h3 : 0 < 3 * denUV u v * (sx u v - (2 + v)) := by nlinarith only [hD, hlo]
    rw [sx_sub_two_add_v_mul hD.ne'] at h3
    have hid : u * (1 - v) * (4 + 2 * v) - (1 + 4 * v - 2 * v ^ 2) =
        (1 - v) * (4 + 2 * v) * (u - u2) := by
      rw [← hv_eq]; unfold vAC; dsimp [u2]
      have h1 : (1 + y) ≠ 0 := by linarith
      have h2 : (2 * y + 1) ≠ 0 := by linarith
      have h3' : (4 * y + 5) ≠ 0 := by linarith
      field_simp [h1, h2, h3']; ring
    rw [hid] at h3
    have hpos : 0 < (1 - v) * (4 + 2 * v) := by nlinarith only [hv, hv_half]
    nlinarith only [h3, hpos]
  let x : ℝ := (u - u2) / (1 - u)
  have hx : 0 < x := div_pos (sub_pos.mpr hu2_lt) (sub_pos.mpr hu1)
  have hu_eq : uAC x y = u := by
    have hd : (2 * y + 1) * (4 * y + 5) ≠ 0 := by positivity
    have h1 : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
    have h1x : 1 + x ≠ 0 := by positivity
    have hu2 : 2 * y ^ 2 + 8 * y + 5 = u2 * ((2 * y + 1) * (4 * y + 5)) := by
      dsimp [u2]; field_simp [hd]
    have hx_mul : x * (1 - u) = u - u2 := by dsimp [x]; field_simp [h1]
    unfold uAC
    rw [hu2, div_eq_iff (mul_ne_zero h1x hd)]
    have hstep : u2 + x = u * (1 + x) := by
      calc u2 + x = u + (x - (u - u2)) := by ring
        _ = u + (x - x * (1 - u)) := by rw [← hx_mul]
        _ = u * (1 + x) := by ring
    calc u2 * ((2 * y + 1) * (4 * y + 5)) + x * ((2 * y + 1) * (4 * y + 5))
        = (u2 + x) * ((2 * y + 1) * (4 * y + 5)) := by ring
      _ = u * (1 + x) * ((2 * y + 1) * (4 * y + 5)) := by rw [hstep]
      _ = u * ((1 + x) * ((2 * y + 1) * (4 * y + 5))) := by ring
  simpa [hu_eq, hv_eq] using ac_open hx hy

theorem five_ac {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v)
    (hv_half : v ≤ 1 / 2) (hlo : 2 + v ≤ sx u v) :
    Published (Skew.beveled 1 u v) 5 := by
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1 / 2 ∧ 2 + p.2 < sx p.1 p.2}
  refine bevel_closure (S := S) (fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1.trans (by norm_num),
    five_ac_open hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2⟩) hu hu1 hv (hv_half.trans_lt (by norm_num)) ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min (min (ε / 4) ((1 - u) / 2)) (v / 2)
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (by linarith)) (by linarith)
  have hδ_e : δ ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_u : δ ≤ (1 - u) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_v : δ ≤ v / 2 := min_le_right _ _
  refine ⟨(u + δ, v - δ), ?_, ?_⟩
  · refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    have hD0 := denUV_pos hu hu1 hv (hv_half.trans_lt (by norm_num))
    have hD1 := denUV_pos (by linarith : 0 < u + δ) (by linarith : u + δ < 1)
      (by linarith : 0 < v - δ) (by linarith : v - δ < 1)
    have h0 : 0 ≤ 3 * denUV u v * (sx u v - (2 + v)) := by nlinarith only [hD0, hlo]
    rw [sx_sub_two_add_v_mul hD0.ne'] at h0
    have hid1 := sx_sub_two_add_v_mul hD1.ne'
    have hinc : u * (1 - v) * (4 + 2 * v) - (1 + 4 * v - 2 * v ^ 2) <
        (u + δ) * (1 - (v - δ)) * (4 + 2 * (v - δ)) - (1 + 4 * (v - δ) - 2 * (v - δ) ^ 2) := by
      have ha : (1 - v) * (4 + 2 * v) ≤ (1 - (v - δ)) * (4 + 2 * (v - δ)) := by
        have hd : (1 - (v - δ)) * (4 + 2 * (v - δ)) - (1 - v) * (4 + 2 * v) = δ * (2 + 4 * v - 2 * δ) := by ring
        nlinarith only [hd, hδ, hv, hδ_v]
      have hb : 1 + 4 * (v - δ) - 2 * (v - δ) ^ 2 < 1 + 4 * v - 2 * v ^ 2 := by
        have hd : (1 + 4 * v - 2 * v ^ 2) - (1 + 4 * (v - δ) - 2 * (v - δ) ^ 2) = δ * (4 - 4 * v + 2 * δ) := by ring
        nlinarith only [hd, hδ, hv_half]
      have hc : 0 < δ * ((1 - (v - δ)) * (4 + 2 * (v - δ))) := by
        have h1 : 0 < 1 - (v - δ) := by linarith
        have h2 : 0 < 4 + 2 * (v - δ) := by linarith
        positivity
      nlinarith only [hu, ha, hb, hc]
    nlinarith only [h0, hinc, hid1, hD1]
  · rw [dist_comm, Prod.dist_eq, max_lt_iff]; dsimp only
    constructor
    · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; linarith
    · rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]; linarith

theorem five_ac_sym {u v : ℝ} (hu : 0 < u) (hu_half : u ≤ 1 / 2) (hv : 0 < v) (hv1 : v < 1)
    (hlo : 2 + u ≤ sy u v) : Published (Skew.beveled 1 u v) 5 := by
  have hsym : sx v u = sy u v := by unfold sx sy fx gy denUV; ring_nf
  exact exchange_n (five_ac hv hv1 hu hu_half (by linarith only [hlo, hsym]))

end PentMix.Table.Param.SkewFiveAC
