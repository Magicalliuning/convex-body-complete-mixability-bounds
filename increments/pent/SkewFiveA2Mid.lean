import SkewFiveA2MidData
import SkewFiveFast

/-! End-to-end proof of 5-copy complete mixability for Region A2Mid (`6/25 ≤ v ≤ 1/2, 2 + (v - 6/25)/2 ≤ sx u v ≤ 2 + v`). -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.SkewFiveA2Mid
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open PentMix.Table.Param.SkewOut PentMix.Table.Param.SkewFive
open PentMix.Table.Param.SkewFiveFast
open PentMix.Table.Param.Bi PentMix.Table.Param.Birkhoff Normalize

def rP : Poly := [[73112000, 305918600, 470414100, 313982500, 76375000], [136100800, 565767400, 864524100, 573732500, 138875000], [62988800, 259848800, 394110000, 259750000, 62500000]]
def uRP : Poly := [[17612000, 78848600, 127274100, 86912500, 20875000], [51740800, 241977400, 414524100, 307662500, 83375000], [34128800, 163128800, 287250000, 220750000, 62500000]]
def vRP : Poly := [[17546880, 92429584, 173429100, 137133750, 38187500], [32664192, 171170384, 319199100, 250758750, 69437500], [15117312, 78740800, 145770000, 113625000, 31250000]]
def sxRP : Poly := [[146224000, 621341760, 971093058, 658853975, 162678750], [289748480, 1232152928, 1928069100, 1310241250, 324062500], [141094912, 598438400, 933990000, 633125000, 156250000]]
def syRP : Poly := [[146180000, 630545000, 996632550, 681351925, 169084375], [276880000, 1187789800, 1866447300, 1268037500, 312500000], [134415200, 577815200, 912150000, 625000000, 156250000]]
def gNumP : Poly := [[1]]
def gDenP : Poly := [[10820576000, 59898352800, 130805006800, 140552230000, 74100000000, 15275000000], [30963494400, 170852088000, 371908053600, 398369460000, 209400000000, 43050000000], [29465260800, 162009117600, 351401086800, 375082230000, 196500000000, 40275000000], [9322342400, 51055382400, 110298040000, 117265000000, 61200000000, 12500000000]]

def rMid (x y : ℝ) : ℝ := val x y rP
def uRMid (x y : ℝ) : ℝ := val x y uRP
def vRMid (x y : ℝ) : ℝ := val x y vRP
def sxRMid (x y : ℝ) : ℝ := val x y sxRP
def syRMid (x y : ℝ) : ℝ := val x y syRP
def gNumMid : ℝ := 1
def gDenMid (x y : ℝ) : ℝ := val x y gDenP
def gScaleMid (x y : ℝ) : ℝ := gNumMid / gDenMid x y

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
lemma rMid_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < rMid x y := val_pos_of_anyPos hx hy rP rP_nn rP_pos_b
lemma gDenMid_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < gDenMid x y := val_pos_of_anyPos hx hy gDenP gDenP_nn gDenP_pos_b
lemma gScaleMid_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < gScaleMid x y := div_pos one_pos (gDenMid_pos hx hy)

def uMid (x y : ℝ) : ℝ := uRMid x y / rMid x y
def vMid (y : ℝ) : ℝ := (12 + 25 * y) / (50 * (1 + y))
lemma uMid_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < uMid x y := div_pos (val_pos_of_anyPos hx hy uRP uRP_nn uRP_pos_b) (rMid_pos hx hy)
lemma uMid_lt_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : uMid x y < 1 := by
  unfold uMid; rw [div_lt_one (rMid_pos hx hy)]
  have h := val_pos_of_anyPos hx hy (subP rP uRP) r_sub_uR_nn r_sub_uR_pos_b
  rw [val_subP] at h; change 0 < rMid x y - uRMid x y at h; linarith
lemma vMid_pos {y : ℝ} (hy : 0 < y) : 0 < vMid y := by unfold vMid; positivity
lemma vMid_lt_half {y : ℝ} (hy : 0 < y) : vMid y < 1 / 2 := by unfold vMid; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
lemma vMid_gt_6d25 {y : ℝ} (hy : 0 < y) : 6 / 25 < vMid y := by unfold vMid; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
private theorem vMid_div_ok : Bi.eq (times [[12, 25]] rP) (times [[50, 50]] vRP) = true := by decide +kernel
private lemma vMid_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : vMid y = vRMid x y / rMid x y := by
  have h := Bi.verified _ _ vMid_div_ok x y
  have h1 : val x y [[12, 25]] = 12 + 25 * y := by simp [val, atR]; ring
  have h2 : val x y [[50, 50]] = 50 * (1 + y) := by simp [val, atR]; ring
  rw [times_apply, times_apply, h1, h2] at h
  have hr : val x y rP ≠ 0 := (rMid_pos hx hy).ne'; have hd : 50 * (1 + y) ≠ 0 := by positivity
  unfold vMid vRMid rMid; rw [div_eq_div_iff hd hr]; linear_combination h
private theorem sxMid_ok : Bi.eq (scalePoly 3 (times sxRP (denPoly rP uRP vRP))) (scalePoly 5 (plus (times rP (denPoly rP uRP vRP)) (plus (times uRP (times rP rP)) (times (times vRP vRP) (subP rP uRP))))) = true := by decide +kernel
private theorem syMid_ok : Bi.eq (scalePoly 3 (times syRP (denPoly rP uRP vRP))) (scalePoly 5 (plus (times rP (denPoly rP uRP vRP)) (plus (times vRP (times rP rP)) (times (times uRP uRP) (subP rP vRP))))) = true := by decide +kernel
private lemma sxMid_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : sx (uMid x y) (vMid y) = sxRMid x y / rMid x y := by
  rw [vMid_eq_div hx hy]; unfold uMid
  exact sx_eq_div_of_poly rP uRP vRP sxRP (rMid_pos hx hy) (uMid_pos hx hy) (uMid_lt_one hx hy) (by change 0 < vRMid x y / rMid x y; rw [← vMid_eq_div hx hy]; exact vMid_pos hy) (by change vRMid x y / rMid x y < 1; rw [← vMid_eq_div hx hy]; exact (vMid_lt_half hy).trans (by norm_num)) sxMid_ok
private lemma syMid_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : sy (uMid x y) (vMid y) = syRMid x y / rMid x y := by
  rw [vMid_eq_div hx hy]; unfold uMid
  exact sy_eq_div_of_poly rP uRP vRP syRP (rMid_pos hx hy) (uMid_pos hx hy) (uMid_lt_one hx hy) (by change 0 < vRMid x y / rMid x y; rw [← vMid_eq_div hx hy]; exact vMid_pos hy) (by change vRMid x y / rMid x y < 1; rw [← vMid_eq_div hx hy]; exact (vMid_lt_half hy).trans (by norm_num)) syMid_ok
private theorem sxMid_hid_ok : Bi.eq (times (scalePoly 50 sxRP) [[1], [1]]) (plus (plus (scalePoly 94 rP) (scalePoly 25 vRP)) (times [[0], [1]] (plus (scalePoly 100 rP) (scalePoly 50 vRP)))) = true := by decide +kernel
private theorem b1_Mid_nn : nn (subP sxRP (scalePoly 2 rP)) = true := by decide +kernel
private theorem b2_Mid_nn : nn (subP (plus (scalePoly 2 rP) vRP) sxRP) = true := by decide +kernel
private theorem b3_Mid_nn : nn (subP (plus (scalePoly 2 rP) uRP) syRP) = true := by decide +kernel
lemma bounds_Mid {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 ≤ sx (uMid x y) (vMid y) ∧ sx (uMid x y) (vMid y) ≤ 2 + vMid y ∧ sy (uMid x y) (vMid y) ≤ 2 + uMid x y := by
  rw [sxMid_eq_div hx hy, syMid_eq_div hx hy, vMid_eq_div hx hy]; unfold uMid; have hr := rMid_pos hx hy; refine ⟨?_, ?_, ?_⟩
  · have h := Bi.nonneg _ b1_Mid_nn hx.le hy.le; simp only [val_subP, val_scalePoly, Int.cast_ofNat] at h
    change 0 ≤ sxRMid x y - 2 * rMid x y at h; rw [le_div_iff₀ hr]; linarith
  · have h := Bi.nonneg _ b2_Mid_nn hx.le hy.le; simp only [val_subP, plus_apply, val_scalePoly, Int.cast_ofNat] at h
    change 0 ≤ 2 * rMid x y + vRMid x y - sxRMid x y at h; rw [div_le_iff₀ hr]; nlinarith [div_mul_cancel₀ (vRMid x y) hr.ne']
  · have h := Bi.nonneg _ b3_Mid_nn hx.le hy.le; simp only [val_subP, plus_apply, val_scalePoly, Int.cast_ofNat] at h
    change 0 ≤ 2 * rMid x y + uRMid x y - syRMid x y at h; rw [div_le_iff₀ hr]; nlinarith [div_mul_cancel₀ (uRMid x y) hr.ne']

def pt (x y : ℝ) : Fin 8 → E
  | 0 => O
  | 1 => B 1
  | 2 => C 1 (uMid x y)
  | 3 => D 1 (vMid y)
  | 4 => E₀ 1
  | 5 => xy (sx (uMid x y) (vMid y) - 1 - vMid y) 0
  | 6 => xy 0 (sy (uMid x y) (vMid y) - 1 - uMid x y)
  | 7 => xy (sx (uMid x y) (vMid y) - 2) (sy (uMid x y) (vMid y) - 1 - uMid x y)

def triA (t : Fin 43) : Fin 8 := match t.1 with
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
  | 14 => ⟨0, of_decide_eq_true rfl⟩
  | 15 => ⟨0, of_decide_eq_true rfl⟩
  | 16 => ⟨0, of_decide_eq_true rfl⟩
  | 17 => ⟨1, of_decide_eq_true rfl⟩
  | 18 => ⟨1, of_decide_eq_true rfl⟩
  | 19 => ⟨1, of_decide_eq_true rfl⟩
  | 20 => ⟨1, of_decide_eq_true rfl⟩
  | 21 => ⟨1, of_decide_eq_true rfl⟩
  | 22 => ⟨1, of_decide_eq_true rfl⟩
  | 23 => ⟨1, of_decide_eq_true rfl⟩
  | 24 => ⟨1, of_decide_eq_true rfl⟩
  | 25 => ⟨1, of_decide_eq_true rfl⟩
  | 26 => ⟨1, of_decide_eq_true rfl⟩
  | 27 => ⟨2, of_decide_eq_true rfl⟩
  | 28 => ⟨2, of_decide_eq_true rfl⟩
  | 29 => ⟨2, of_decide_eq_true rfl⟩
  | 30 => ⟨2, of_decide_eq_true rfl⟩
  | 31 => ⟨2, of_decide_eq_true rfl⟩
  | 32 => ⟨2, of_decide_eq_true rfl⟩
  | 33 => ⟨2, of_decide_eq_true rfl⟩
  | 34 => ⟨2, of_decide_eq_true rfl⟩
  | 35 => ⟨3, of_decide_eq_true rfl⟩
  | 36 => ⟨3, of_decide_eq_true rfl⟩
  | 37 => ⟨3, of_decide_eq_true rfl⟩
  | 38 => ⟨3, of_decide_eq_true rfl⟩
  | 39 => ⟨3, of_decide_eq_true rfl⟩
  | 40 => ⟨4, of_decide_eq_true rfl⟩
  | 41 => ⟨4, of_decide_eq_true rfl⟩
  | _ => ⟨5, of_decide_eq_true rfl⟩
def triB (t : Fin 43) : Fin 8 := match t.1 with
  | 0 => ⟨1, of_decide_eq_true rfl⟩
  | 1 => ⟨1, of_decide_eq_true rfl⟩
  | 2 => ⟨1, of_decide_eq_true rfl⟩
  | 3 => ⟨1, of_decide_eq_true rfl⟩
  | 4 => ⟨2, of_decide_eq_true rfl⟩
  | 5 => ⟨2, of_decide_eq_true rfl⟩
  | 6 => ⟨2, of_decide_eq_true rfl⟩
  | 7 => ⟨2, of_decide_eq_true rfl⟩
  | 8 => ⟨2, of_decide_eq_true rfl⟩
  | 9 => ⟨3, of_decide_eq_true rfl⟩
  | 10 => ⟨3, of_decide_eq_true rfl⟩
  | 11 => ⟨3, of_decide_eq_true rfl⟩
  | 12 => ⟨4, of_decide_eq_true rfl⟩
  | 13 => ⟨4, of_decide_eq_true rfl⟩
  | 14 => ⟨5, of_decide_eq_true rfl⟩
  | 15 => ⟨5, of_decide_eq_true rfl⟩
  | 16 => ⟨6, of_decide_eq_true rfl⟩
  | 17 => ⟨2, of_decide_eq_true rfl⟩
  | 18 => ⟨2, of_decide_eq_true rfl⟩
  | 19 => ⟨2, of_decide_eq_true rfl⟩
  | 20 => ⟨2, of_decide_eq_true rfl⟩
  | 21 => ⟨3, of_decide_eq_true rfl⟩
  | 22 => ⟨3, of_decide_eq_true rfl⟩
  | 23 => ⟨3, of_decide_eq_true rfl⟩
  | 24 => ⟨5, of_decide_eq_true rfl⟩
  | 25 => ⟨5, of_decide_eq_true rfl⟩
  | 26 => ⟨6, of_decide_eq_true rfl⟩
  | 27 => ⟨3, of_decide_eq_true rfl⟩
  | 28 => ⟨3, of_decide_eq_true rfl⟩
  | 29 => ⟨3, of_decide_eq_true rfl⟩
  | 30 => ⟨3, of_decide_eq_true rfl⟩
  | 31 => ⟨4, of_decide_eq_true rfl⟩
  | 32 => ⟨4, of_decide_eq_true rfl⟩
  | 33 => ⟨5, of_decide_eq_true rfl⟩
  | 34 => ⟨5, of_decide_eq_true rfl⟩
  | 35 => ⟨4, of_decide_eq_true rfl⟩
  | 36 => ⟨4, of_decide_eq_true rfl⟩
  | 37 => ⟨4, of_decide_eq_true rfl⟩
  | 38 => ⟨5, of_decide_eq_true rfl⟩
  | 39 => ⟨6, of_decide_eq_true rfl⟩
  | 40 => ⟨5, of_decide_eq_true rfl⟩
  | 41 => ⟨6, of_decide_eq_true rfl⟩
  | _ => ⟨6, of_decide_eq_true rfl⟩
def triC (t : Fin 43) : Fin 8 := match t.1 with
  | 0 => ⟨2, of_decide_eq_true rfl⟩
  | 1 => ⟨3, of_decide_eq_true rfl⟩
  | 2 => ⟨6, of_decide_eq_true rfl⟩
  | 3 => ⟨7, of_decide_eq_true rfl⟩
  | 4 => ⟨3, of_decide_eq_true rfl⟩
  | 5 => ⟨4, of_decide_eq_true rfl⟩
  | 6 => ⟨5, of_decide_eq_true rfl⟩
  | 7 => ⟨6, of_decide_eq_true rfl⟩
  | 8 => ⟨7, of_decide_eq_true rfl⟩
  | 9 => ⟨4, of_decide_eq_true rfl⟩
  | 10 => ⟨5, of_decide_eq_true rfl⟩
  | 11 => ⟨6, of_decide_eq_true rfl⟩
  | 12 => ⟨5, of_decide_eq_true rfl⟩
  | 13 => ⟨7, of_decide_eq_true rfl⟩
  | 14 => ⟨6, of_decide_eq_true rfl⟩
  | 15 => ⟨7, of_decide_eq_true rfl⟩
  | 16 => ⟨7, of_decide_eq_true rfl⟩
  | 17 => ⟨3, of_decide_eq_true rfl⟩
  | 18 => ⟨5, of_decide_eq_true rfl⟩
  | 19 => ⟨6, of_decide_eq_true rfl⟩
  | 20 => ⟨7, of_decide_eq_true rfl⟩
  | 21 => ⟨5, of_decide_eq_true rfl⟩
  | 22 => ⟨6, of_decide_eq_true rfl⟩
  | 23 => ⟨7, of_decide_eq_true rfl⟩
  | 24 => ⟨6, of_decide_eq_true rfl⟩
  | 25 => ⟨7, of_decide_eq_true rfl⟩
  | 26 => ⟨7, of_decide_eq_true rfl⟩
  | 27 => ⟨4, of_decide_eq_true rfl⟩
  | 28 => ⟨5, of_decide_eq_true rfl⟩
  | 29 => ⟨6, of_decide_eq_true rfl⟩
  | 30 => ⟨7, of_decide_eq_true rfl⟩
  | 31 => ⟨5, of_decide_eq_true rfl⟩
  | 32 => ⟨6, of_decide_eq_true rfl⟩
  | 33 => ⟨6, of_decide_eq_true rfl⟩
  | 34 => ⟨7, of_decide_eq_true rfl⟩
  | 35 => ⟨5, of_decide_eq_true rfl⟩
  | 36 => ⟨6, of_decide_eq_true rfl⟩
  | 37 => ⟨7, of_decide_eq_true rfl⟩
  | 38 => ⟨7, of_decide_eq_true rfl⟩
  | 39 => ⟨7, of_decide_eq_true rfl⟩
  | 40 => ⟨6, of_decide_eq_true rfl⟩
  | 41 => ⟨7, of_decide_eq_true rfl⟩
  | _ => ⟨7, of_decide_eq_true rfl⟩
def triPts (x y : ℝ) (t : Fin 43) : E × E × E := (pt x y (triA t), pt x y (triB t), pt x y (triC t))


def pX (k : Fin 8) : Poly := match k.1 with
  | 0 => []
  | 1 => [[73112000, 305918600, 470414100, 313982500, 76375000], [136100800, 565767400, 864524100, 573732500, 138875000], [62988800, 259848800, 394110000, 259750000, 62500000]]
  | 2 => [[73112000, 305918600, 470414100, 313982500, 76375000], [136100800, 565767400, 864524100, 573732500, 138875000], [62988800, 259848800, 394110000, 259750000, 62500000]]
  | 3 => [[17546880, 92429584, 173429100, 137133750, 38187500], [32664192, 171170384, 319199100, 250758750, 69437500], [15117312, 78740800, 145770000, 113625000, 31250000]]
  | 4 => []
  | 5 => [[55565120, 222993576, 327249858, 207737725, 48116250], [120983488, 495215144, 744345900, 485750000, 115750000], [62988800, 259848800, 394110000, 259750000, 62500000]]
  | 6 => []
  | _ => [[0, 9504560, 30264858, 30888975, 9928750], [17546880, 100618128, 199020900, 162776250, 46312500], [15117312, 78740800, 145770000, 113625000, 31250000]]
def pY (k : Fin 8) : Poly := match k.1 with
  | 0 => []
  | 1 => []
  | 2 => [[17612000, 78848600, 127274100, 86912500, 20875000], [51740800, 241977400, 414524100, 307662500, 83375000], [34128800, 163128800, 287250000, 220750000, 62500000]]
  | 3 => [[73112000, 305918600, 470414100, 313982500, 76375000], [136100800, 565767400, 864524100, 573732500, 138875000], [62988800, 259848800, 394110000, 259750000, 62500000]]
  | 4 => [[73112000, 305918600, 470414100, 313982500, 76375000], [136100800, 565767400, 864524100, 573732500, 138875000], [62988800, 259848800, 394110000, 259750000, 62500000]]
  | 5 => []
  | 6 => [[55456000, 245777800, 398944350, 280456925, 71834375], [89038400, 380045000, 587399100, 386642500, 90250000], [37297600, 154837600, 230790000, 144500000, 31250000]]
  | _ => [[55456000, 245777800, 398944350, 280456925, 71834375], [89038400, 380045000, 587399100, 386642500, 90250000], [37297600, 154837600, 230790000, 144500000, 31250000]]
def detP (a b c : Fin 8) : Poly :=
  subP (times (subP (pX b) (pX a)) (subP (pY c) (pY a)))
    (times (subP (pY b) (pY a)) (subP (pX c) (pX a)))
def qFacP : Poly := [[494000, 1399450, 1287325, 381875], [425600, 1180600, 1067500, 312500]]
theorem rSq_ok : Bi.eq (times gNumP (times rP rP)) (times qFacP gDenP) = true := by decide +kernel
theorem det_poly_ok : ∀ t : Fin 43,
    Bi.eq (detP (triA t) (triB t) (triC t)) (times qFacP (scalePoly (sgn t) (DPoly t))) = true := by decide +kernel


private lemma r_eq_val (x y : ℝ) : val x y rP = rMid x y := rfl
private lemma gNum_eq_val (x y : ℝ) : val x y gNumP = gNumMid := by simp [gNumP, gNumMid, val, atR]
private lemma gDen_eq_val (x y : ℝ) : val x y gDenP = gDenMid x y := rfl
private def pXExpr (k : Fin 8) : Poly := match k.1 with
  | 0 => []
  | 1 => rP
  | 2 => rP
  | 3 => vRP
  | 4 => []
  | 5 => subP (subP sxRP rP) vRP
  | 6 => []
  | _ => subP sxRP (scalePoly 2 rP)
private def pYExpr (k : Fin 8) : Poly := match k.1 with
  | 0 => []
  | 1 => []
  | 2 => uRP
  | 3 => rP
  | 4 => rP
  | 5 => []
  | 6 => subP (subP syRP rP) uRP
  | _ => subP (subP syRP rP) uRP
private theorem pX_ok : ∀ k : Fin 8, Bi.eq (pX k) (pXExpr k) = true := by decide +kernel
private theorem pY_ok : ∀ k : Fin 8, Bi.eq (pY k) (pYExpr k) = true := by decide +kernel
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
private lemma pt_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : Fin 8) :
    pt x y k = xy (val x y (pX k) / rMid x y) (val x y (pY k) / rMid x y) := by
  have hr := (rMid_pos hx hy).ne'
  have hpx := Bi.verified _ _ (pX_ok k) x y
  have hpy := Bi.verified _ _ (pY_ok k) x y
  have hval_nil : val x y [] = 0 := rfl
  have hr' : val x y rP ≠ 0 := hr
  rw [hpx, hpy]
  fin_cases k
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxMid_eq_div hx hy])
    all_goals (try rw [syMid_eq_div hx hy])
    all_goals (try rw [vMid_eq_div hx hy])
    all_goals (try unfold uMid)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rMid, uRMid, vRMid, sxRMid, syRMid, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxMid_eq_div hx hy])
    all_goals (try rw [syMid_eq_div hx hy])
    all_goals (try rw [vMid_eq_div hx hy])
    all_goals (try unfold uMid)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rMid, uRMid, vRMid, sxRMid, syRMid, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxMid_eq_div hx hy])
    all_goals (try rw [syMid_eq_div hx hy])
    all_goals (try rw [vMid_eq_div hx hy])
    all_goals (try unfold uMid)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rMid, uRMid, vRMid, sxRMid, syRMid, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxMid_eq_div hx hy])
    all_goals (try rw [syMid_eq_div hx hy])
    all_goals (try rw [vMid_eq_div hx hy])
    all_goals (try unfold uMid)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rMid, uRMid, vRMid, sxRMid, syRMid, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxMid_eq_div hx hy])
    all_goals (try rw [syMid_eq_div hx hy])
    all_goals (try rw [vMid_eq_div hx hy])
    all_goals (try unfold uMid)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rMid, uRMid, vRMid, sxRMid, syRMid, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxMid_eq_div hx hy])
    all_goals (try rw [syMid_eq_div hx hy])
    all_goals (try rw [vMid_eq_div hx hy])
    all_goals (try unfold uMid)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rMid, uRMid, vRMid, sxRMid, syRMid, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxMid_eq_div hx hy])
    all_goals (try rw [syMid_eq_div hx hy])
    all_goals (try rw [vMid_eq_div hx hy])
    all_goals (try unfold uMid)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rMid, uRMid, vRMid, sxRMid, syRMid, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxMid_eq_div hx hy])
    all_goals (try rw [syMid_eq_div hx hy])
    all_goals (try rw [vMid_eq_div hx hy])
    all_goals (try unfold uMid)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rMid, uRMid, vRMid, sxRMid, syRMid, Int.cast_ofNat]; try field_simp [hr']; try ring)

private lemma det_tri {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : Fin 43) :
    det (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 =
      gScaleMid x y * ((sgn t : ℝ) * val x y (DPoly t)) := by
  have h1 := Bi.verified _ _ (det_poly_ok t) x y
  have h2 := Bi.verified _ _ rSq_ok x y
  simp only [detP, times_apply, val_subP, val_scalePoly] at h1
  simp only [times_apply, gNum_eq_val, r_eq_val, gDen_eq_val] at h2
  have hr := (rMid_pos hx hy).ne'
  have hg := (gDenMid_pos hx hy).ne'
  dsimp only [triPts]
  rw [pt_eq hx hy, pt_eq hx hy, pt_eq hx hy, det_xy_div hr, gScaleMid]
  field_simp [hr, hg]
  rw [h1]; linear_combination -((sgn t : ℝ) * val x y (DPoly t)) * h2

private lemma D_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : Fin 43) : val x y (DPoly t) ≠ 0 :=
  (val_pos_of_anyPos hx hy (DPoly t) (D_nn t) (D_pos_b t)).ne'
private lemma sgn_pm (t : Fin 43) : sgn t = 1 ∨ sgn t = -1 := by fin_cases t <;> simp [sgn]

def triIdx (t : Fin 43) : Fin 8 × Fin 8 × Fin 8 := (triA t, triB t, triC t)

def xIdx (r : Fin 7) (i : Fin 5) : Fin 8 := match r.1, i.1 with
  | 0, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 0, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 0, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 0, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 0, 4 => ⟨7, of_decide_eq_true rfl⟩
  | 1, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 1, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 1, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 1, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 1, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 2, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 2, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 2, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 2, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 2, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 3, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 3, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 3, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 3, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 3, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 4, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 4, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 4, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 4, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 4, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 5, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 5, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 5, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 5, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 5, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 6, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 6, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 6, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 6, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 6, 4 => ⟨7, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩

def yIdx (r : Fin 7) (i : Fin 5) : Fin 8 := match r.1, i.1 with
  | 0, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 0, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 0, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 0, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 0, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 1, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 1, 1 => ⟨5, of_decide_eq_true rfl⟩
  | 1, 2 => ⟨0, of_decide_eq_true rfl⟩
  | 1, 3 => ⟨6, of_decide_eq_true rfl⟩
  | 1, 4 => ⟨3, of_decide_eq_true rfl⟩
  | 2, 0 => ⟨5, of_decide_eq_true rfl⟩
  | 2, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 2, 2 => ⟨6, of_decide_eq_true rfl⟩
  | 2, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 2, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 3, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 3, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 3, 2 => ⟨5, of_decide_eq_true rfl⟩
  | 3, 3 => ⟨6, of_decide_eq_true rfl⟩
  | 3, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 4, 0 => ⟨5, of_decide_eq_true rfl⟩
  | 4, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 4, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 4, 3 => ⟨6, of_decide_eq_true rfl⟩
  | 4, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 5, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 5, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 5, 2 => ⟨6, of_decide_eq_true rfl⟩
  | 5, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 5, 4 => ⟨5, of_decide_eq_true rfl⟩
  | 6, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 6, 1 => ⟨7, of_decide_eq_true rfl⟩
  | 6, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 6, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 6, 4 => ⟨1, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩

def zIdx (r : Fin 7) (i : Fin 5) : Fin 8 := match r.1, i.1 with
  | 0, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 0, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 0, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 0, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 0, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 1, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 1, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 1, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 1, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 1, 4 => ⟨7, of_decide_eq_true rfl⟩
  | 2, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 2, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 2, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 2, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 2, 4 => ⟨7, of_decide_eq_true rfl⟩
  | 3, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 3, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 3, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 3, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 3, 4 => ⟨7, of_decide_eq_true rfl⟩
  | 4, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 4, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 4, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 4, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 4, 4 => ⟨7, of_decide_eq_true rfl⟩
  | 5, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 5, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 5, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 5, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 5, 4 => ⟨7, of_decide_eq_true rfl⟩
  | 6, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 6, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 6, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 6, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 6, 4 => ⟨6, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩

def Xblk (x y : ℝ) (r : Fin 7) (i : Fin 5) : E := pt x y (xIdx r i)
def Yblk (x y : ℝ) (r : Fin 7) (i : Fin 5) : E := pt x y (yIdx r i)
def Zblk (x y : ℝ) (r : Fin 7) (i : Fin 5) : E := pt x y (zIdx r i)

private lemma cols_Mid {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (![O, C 1 (uMid x y), D 1 (vMid y), xy (sx (uMid x y) (vMid y) - 1 - vMid y) 0, xy 0 (sy (uMid x y) (vMid y) - 1 - uMid x y)] ∈ Slice5 (uMid x y) (vMid y)) ∧
    (![O, B 1, C 1 (uMid x y), E₀ 1, xy (sx (uMid x y) (vMid y) - 2) (sy (uMid x y) (vMid y) - 1 - uMid x y)] ∈ Slice5 (uMid x y) (vMid y)) := by
  have hu := uMid_pos hx hy; have hu1 := uMid_lt_one hx hy
  have hv := vMid_pos hy; have hv1 : vMid y < 1 := (vMid_lt_half hy).trans (by norm_num)
  have hb := bounds_Mid hx hy
  have hsy_gt := sy_gt_one_add_u hu hu1 hv hv1
  have hsx_lt := sx_lt_three hu hu1 hv hv1
  exact ⟨col_OCD_axis hu hu1 hv hv1 (by linarith) hb.2.1 hsy_gt.le hb.2.2,
    col_ABCE hu hu1 hv hv1 hb.1 hsx_lt.le hsy_gt.le hb.2.2 (bevel_qD hu hu1 hv hv1).le⟩

def baseCol0 : Fin 5 → Fin 8 := ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
def baseCol1 : Fin 5 → Fin 8 := ![⟨0, of_decide_eq_true rfl⟩, ⟨1, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩]

def XblkWhich (r : Fin 7) : Bool := match r.1 with
  | 0 => false
  | 1 => true
  | 2 => true
  | 3 => true
  | 4 => true
  | 5 => true
  | _ => false
def XblkPerm (r : Fin 7) (i : Fin 5) : Fin 5 := match r.1, i.1 with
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
  | 4, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 4, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 4, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 4, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 4, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 5, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 5, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 5, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 5, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 5, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 6, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 6, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 6, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 6, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 6, 4 => ⟨4, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩
private theorem Xblk_perm_inj : ∀ r : Fin 7, ∀ i j : Fin 5, XblkPerm r i = XblkPerm r j → i = j := by decide +kernel
private theorem Xblk_perm_eq : ∀ r : Fin 7, ∀ i : Fin 5, xIdx r i = (if XblkWhich r then baseCol0 else baseCol1) (XblkPerm r i) := by decide +kernel
private lemma Xblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 7) :
    Xblk x y r ∈ Slice5 (uMid x y) (vMid y) := by
  have hbase := cols_Mid hx hy
  have hb : (fun i => pt x y ((if XblkWhich r then baseCol0 else baseCol1) i)) ∈ Slice5 (uMid x y) (vMid y) := by
    cases hw : XblkWhich r <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · convert hbase.2 using 1; ext i; fin_cases i <;> rfl
    · convert hbase.1 using 1; ext i; fin_cases i <;> rfl
  exact slice5_of_perm (pt x y) _ (xIdx r) hb (XblkPerm r) (Xblk_perm_inj r) (Xblk_perm_eq r)

def YblkWhich (r : Fin 7) : Bool := match r.1 with
  | 0 => false
  | 1 => true
  | 2 => true
  | 3 => true
  | 4 => true
  | 5 => true
  | _ => false
def YblkPerm (r : Fin 7) (i : Fin 5) : Fin 5 := match r.1, i.1 with
  | 0, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 0, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 0, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 0, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 0, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 1, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 1, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 1, 2 => ⟨0, of_decide_eq_true rfl⟩
  | 1, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 1, 4 => ⟨2, of_decide_eq_true rfl⟩
  | 2, 0 => ⟨3, of_decide_eq_true rfl⟩
  | 2, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 2, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 2, 3 => ⟨1, of_decide_eq_true rfl⟩
  | 2, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 3, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 3, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 3, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 3, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 3, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 4, 0 => ⟨3, of_decide_eq_true rfl⟩
  | 4, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 4, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 4, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 4, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 5, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 5, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 5, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 5, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 5, 4 => ⟨3, of_decide_eq_true rfl⟩
  | 6, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 6, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 6, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 6, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 6, 4 => ⟨1, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩
private theorem Yblk_perm_inj : ∀ r : Fin 7, ∀ i j : Fin 5, YblkPerm r i = YblkPerm r j → i = j := by decide +kernel
private theorem Yblk_perm_eq : ∀ r : Fin 7, ∀ i : Fin 5, yIdx r i = (if YblkWhich r then baseCol0 else baseCol1) (YblkPerm r i) := by decide +kernel
private lemma Yblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 7) :
    Yblk x y r ∈ Slice5 (uMid x y) (vMid y) := by
  have hbase := cols_Mid hx hy
  have hb : (fun i => pt x y ((if YblkWhich r then baseCol0 else baseCol1) i)) ∈ Slice5 (uMid x y) (vMid y) := by
    cases hw : YblkWhich r <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · convert hbase.2 using 1; ext i; fin_cases i <;> rfl
    · convert hbase.1 using 1; ext i; fin_cases i <;> rfl
  exact slice5_of_perm (pt x y) _ (yIdx r) hb (YblkPerm r) (Yblk_perm_inj r) (Yblk_perm_eq r)

def ZblkWhich (r : Fin 7) : Bool := match r.1 with
  | 0 => true
  | 1 => false
  | 2 => false
  | 3 => false
  | 4 => false
  | 5 => false
  | _ => true
def ZblkPerm (r : Fin 7) (i : Fin 5) : Fin 5 := match r.1, i.1 with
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
  | 4, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 4, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 4, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 4, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 4, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 5, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 5, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 5, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 5, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 5, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 6, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 6, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 6, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 6, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 6, 4 => ⟨4, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩
private theorem Zblk_perm_inj : ∀ r : Fin 7, ∀ i j : Fin 5, ZblkPerm r i = ZblkPerm r j → i = j := by decide +kernel
private theorem Zblk_perm_eq : ∀ r : Fin 7, ∀ i : Fin 5, zIdx r i = (if ZblkWhich r then baseCol0 else baseCol1) (ZblkPerm r i) := by decide +kernel
private lemma Zblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 7) :
    Zblk x y r ∈ Slice5 (uMid x y) (vMid y) := by
  have hbase := cols_Mid hx hy
  have hb : (fun i => pt x y ((if ZblkWhich r then baseCol0 else baseCol1) i)) ∈ Slice5 (uMid x y) (vMid y) := by
    cases hw : ZblkWhich r <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · convert hbase.2 using 1; ext i; fin_cases i <;> rfl
    · convert hbase.1 using 1; ext i; fin_cases i <;> rfl
  exact slice5_of_perm (pt x y) _ (zIdx r) hb (ZblkPerm r) (Zblk_perm_inj r) (Zblk_perm_eq r)

private lemma det_tri_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : Fin 43) :
    det (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 ≠ 0 := by
  rw [det_tri hx hy t]
  have hg := (gScaleMid_pos hx hy).ne'
  have hs : (sgn t : ℝ) ≠ 0 := by rcases sgn_pm t with h | h <;> simp [h]
  exact mul_ne_zero hg (mul_ne_zero hs (D_ne hx hy t))

private theorem slot_perm_ok : ∀ (r : Fin 7) (i j : Fin 5), (match slot r i j with | none => true | some t => isPerm3 (triIdx t) (xIdx r i, yIdx r i, zIdx r j)) = true := by decide +kernel

private lemma det_slot_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 7) (i j : Fin 5) (t : Fin 43)
    (hs : slot r i j = some t) : det (Xblk x y r i) (Yblk x y r i) (Zblk x y r j) ≠ 0 := by
  have hp := slot_perm_ok r i j; rw [hs] at hp
  exact det_ne_of_isPerm3 (pt x y) hp (det_tri_ne hx hy t)

private lemma circ_slot_eq {x y : ℝ} (r : Fin 7) (i j : Fin 5) (t : Fin 43)
    (hs : slot r i j = some t) (F : E → E → ℝ) (hF : PathLaw F) :
    circulation F (Xblk x y r i) (Yblk x y r i) (Zblk x y r j) /
      det (Xblk x y r i) (Yblk x y r i) (Zblk x y r j) =
    circulation F (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 /
      det (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 := by
  have hp := slot_perm_ok r i j; rw [hs] at hp
  exact circ_div_det_of_isPerm3 (pt x y) hp F hF

def edgeArr (e : Fin 25) : Fin 8 × Fin 8 := match e.1 with
  | 0 => (⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩)
  | 1 => (⟨0, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩)
  | 2 => (⟨0, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 3 => (⟨0, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 4 => (⟨0, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 5 => (⟨1, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩)
  | 6 => (⟨1, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩)
  | 7 => (⟨1, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 8 => (⟨1, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 9 => (⟨1, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 10 => (⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩)
  | 11 => (⟨2, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩)
  | 12 => (⟨2, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 13 => (⟨2, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 14 => (⟨2, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 15 => (⟨3, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩)
  | 16 => (⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 17 => (⟨3, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 18 => (⟨3, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 19 => (⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 20 => (⟨4, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 21 => (⟨4, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 22 => (⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 23 => (⟨5, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | _ => (⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)

def usedPair (u v : Fin 8) : Bool := match u.1, v.1 with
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
  | 0, 7 => true
  | 7, 0 => true
  | 1, 2 => true
  | 2, 1 => true
  | 1, 3 => true
  | 3, 1 => true
  | 1, 5 => true
  | 5, 1 => true
  | 1, 6 => true
  | 6, 1 => true
  | 1, 7 => true
  | 7, 1 => true
  | 2, 3 => true
  | 3, 2 => true
  | 2, 4 => true
  | 4, 2 => true
  | 2, 5 => true
  | 5, 2 => true
  | 2, 6 => true
  | 6, 2 => true
  | 2, 7 => true
  | 7, 2 => true
  | 3, 4 => true
  | 4, 3 => true
  | 3, 5 => true
  | 5, 3 => true
  | 3, 6 => true
  | 6, 3 => true
  | 3, 7 => true
  | 7, 3 => true
  | 4, 5 => true
  | 5, 4 => true
  | 4, 6 => true
  | 6, 4 => true
  | 4, 7 => true
  | 7, 4 => true
  | 5, 6 => true
  | 6, 5 => true
  | 5, 7 => true
  | 7, 5 => true
  | 6, 7 => true
  | 7, 6 => true
  | _, _ => false

def directEdge (u v : Fin 8) : Option (Fin 25) := match u.1, v.1 with
  | 0, 2 => some ⟨0, of_decide_eq_true rfl⟩
  | 0, 3 => some ⟨1, of_decide_eq_true rfl⟩
  | 0, 5 => some ⟨2, of_decide_eq_true rfl⟩
  | 0, 6 => some ⟨3, of_decide_eq_true rfl⟩
  | 0, 7 => some ⟨4, of_decide_eq_true rfl⟩
  | 1, 2 => some ⟨5, of_decide_eq_true rfl⟩
  | 1, 3 => some ⟨6, of_decide_eq_true rfl⟩
  | 1, 5 => some ⟨7, of_decide_eq_true rfl⟩
  | 1, 6 => some ⟨8, of_decide_eq_true rfl⟩
  | 1, 7 => some ⟨9, of_decide_eq_true rfl⟩
  | 2, 3 => some ⟨10, of_decide_eq_true rfl⟩
  | 2, 4 => some ⟨11, of_decide_eq_true rfl⟩
  | 2, 5 => some ⟨12, of_decide_eq_true rfl⟩
  | 2, 6 => some ⟨13, of_decide_eq_true rfl⟩
  | 2, 7 => some ⟨14, of_decide_eq_true rfl⟩
  | 3, 4 => some ⟨15, of_decide_eq_true rfl⟩
  | 3, 5 => some ⟨16, of_decide_eq_true rfl⟩
  | 3, 6 => some ⟨17, of_decide_eq_true rfl⟩
  | 3, 7 => some ⟨18, of_decide_eq_true rfl⟩
  | 4, 5 => some ⟨19, of_decide_eq_true rfl⟩
  | 4, 6 => some ⟨20, of_decide_eq_true rfl⟩
  | 4, 7 => some ⟨21, of_decide_eq_true rfl⟩
  | 5, 6 => some ⟨22, of_decide_eq_true rfl⟩
  | 5, 7 => some ⟨23, of_decide_eq_true rfl⟩
  | 6, 7 => some ⟨24, of_decide_eq_true rfl⟩
  | _, _ => none

def segInc (u v : Fin 8) (e : Fin 25) : ℤ :=
  match directEdge u v with
  | some e0 => if e = e0 then 1 else 0
  | none => match directEdge v u with
    | some e0 => if e = e0 then -1 else 0
    | none => match u.1, v.1 with
      | 0, 1 => (if e.1 = 2 then 1 else 0) + (if e.1 = 7 then -1 else 0)
      | 1, 0 => (if e.1 = 2 then -1 else 0) + (if e.1 = 7 then 1 else 0)
      | 0, 4 => (if e.1 = 3 then 1 else 0) + (if e.1 = 20 then -1 else 0)
      | 4, 0 => (if e.1 = 3 then -1 else 0) + (if e.1 = 20 then 1 else 0)
      | _, _ => 0

def edgeTerms (e : Fin 25) : List (Fin 43 × ℤ) := match e.1 with
  | 0 => [(⟨0, of_decide_eq_true rfl⟩, -1), (⟨4, of_decide_eq_true rfl⟩, 1), (⟨5, of_decide_eq_true rfl⟩, 1), (⟨6, of_decide_eq_true rfl⟩, -1), (⟨7, of_decide_eq_true rfl⟩, 1), (⟨8, of_decide_eq_true rfl⟩, 1)]
  | 1 => [(⟨1, of_decide_eq_true rfl⟩, -1), (⟨4, of_decide_eq_true rfl⟩, -1), (⟨9, of_decide_eq_true rfl⟩, 1), (⟨10, of_decide_eq_true rfl⟩, -1), (⟨11, of_decide_eq_true rfl⟩, 1)]
  | 2 => [(⟨0, of_decide_eq_true rfl⟩, 1), (⟨1, of_decide_eq_true rfl⟩, 1), (⟨2, of_decide_eq_true rfl⟩, 1), (⟨3, of_decide_eq_true rfl⟩, 1), (⟨6, of_decide_eq_true rfl⟩, 1), (⟨10, of_decide_eq_true rfl⟩, 1), (⟨12, of_decide_eq_true rfl⟩, 1), (⟨14, of_decide_eq_true rfl⟩, 1), (⟨15, of_decide_eq_true rfl⟩, 1)]
  | 3 => [(⟨2, of_decide_eq_true rfl⟩, -1), (⟨5, of_decide_eq_true rfl⟩, -1), (⟨7, of_decide_eq_true rfl⟩, -1), (⟨9, of_decide_eq_true rfl⟩, -1), (⟨11, of_decide_eq_true rfl⟩, -1), (⟨12, of_decide_eq_true rfl⟩, -1), (⟨13, of_decide_eq_true rfl⟩, -1), (⟨14, of_decide_eq_true rfl⟩, -1), (⟨16, of_decide_eq_true rfl⟩, -1)]
  | 4 => [(⟨3, of_decide_eq_true rfl⟩, -1), (⟨8, of_decide_eq_true rfl⟩, -1), (⟨13, of_decide_eq_true rfl⟩, 1), (⟨15, of_decide_eq_true rfl⟩, -1), (⟨16, of_decide_eq_true rfl⟩, 1)]
  | 5 => [(⟨0, of_decide_eq_true rfl⟩, 1), (⟨17, of_decide_eq_true rfl⟩, 1), (⟨18, of_decide_eq_true rfl⟩, 1), (⟨19, of_decide_eq_true rfl⟩, 1), (⟨20, of_decide_eq_true rfl⟩, 1)]
  | 6 => [(⟨1, of_decide_eq_true rfl⟩, 1), (⟨17, of_decide_eq_true rfl⟩, -1), (⟨21, of_decide_eq_true rfl⟩, 1), (⟨22, of_decide_eq_true rfl⟩, 1), (⟨23, of_decide_eq_true rfl⟩, 1)]
  | 7 => [(⟨0, of_decide_eq_true rfl⟩, -1), (⟨1, of_decide_eq_true rfl⟩, -1), (⟨2, of_decide_eq_true rfl⟩, -1), (⟨3, of_decide_eq_true rfl⟩, -1), (⟨18, of_decide_eq_true rfl⟩, -1), (⟨21, of_decide_eq_true rfl⟩, -1), (⟨24, of_decide_eq_true rfl⟩, -1), (⟨25, of_decide_eq_true rfl⟩, -1)]
  | 8 => [(⟨2, of_decide_eq_true rfl⟩, 1), (⟨19, of_decide_eq_true rfl⟩, -1), (⟨22, of_decide_eq_true rfl⟩, -1), (⟨24, of_decide_eq_true rfl⟩, 1), (⟨26, of_decide_eq_true rfl⟩, -1)]
  | 9 => [(⟨3, of_decide_eq_true rfl⟩, 1), (⟨20, of_decide_eq_true rfl⟩, -1), (⟨23, of_decide_eq_true rfl⟩, -1), (⟨25, of_decide_eq_true rfl⟩, 1), (⟨26, of_decide_eq_true rfl⟩, 1)]
  | 10 => [(⟨4, of_decide_eq_true rfl⟩, 1), (⟨17, of_decide_eq_true rfl⟩, 1), (⟨27, of_decide_eq_true rfl⟩, 1), (⟨28, of_decide_eq_true rfl⟩, 1), (⟨29, of_decide_eq_true rfl⟩, 1), (⟨30, of_decide_eq_true rfl⟩, 1)]
  | 11 => [(⟨5, of_decide_eq_true rfl⟩, 1), (⟨27, of_decide_eq_true rfl⟩, -1), (⟨31, of_decide_eq_true rfl⟩, 1), (⟨32, of_decide_eq_true rfl⟩, 1)]
  | 12 => [(⟨6, of_decide_eq_true rfl⟩, -1), (⟨18, of_decide_eq_true rfl⟩, 1), (⟨28, of_decide_eq_true rfl⟩, -1), (⟨31, of_decide_eq_true rfl⟩, -1), (⟨33, of_decide_eq_true rfl⟩, -1), (⟨34, of_decide_eq_true rfl⟩, -1)]
  | 13 => [(⟨7, of_decide_eq_true rfl⟩, 1), (⟨19, of_decide_eq_true rfl⟩, 1), (⟨29, of_decide_eq_true rfl⟩, -1), (⟨32, of_decide_eq_true rfl⟩, -1), (⟨33, of_decide_eq_true rfl⟩, 1)]
  | 14 => [(⟨8, of_decide_eq_true rfl⟩, 1), (⟨20, of_decide_eq_true rfl⟩, 1), (⟨30, of_decide_eq_true rfl⟩, -1), (⟨34, of_decide_eq_true rfl⟩, 1)]
  | 15 => [(⟨9, of_decide_eq_true rfl⟩, 1), (⟨27, of_decide_eq_true rfl⟩, 1), (⟨35, of_decide_eq_true rfl⟩, 1), (⟨36, of_decide_eq_true rfl⟩, 1), (⟨37, of_decide_eq_true rfl⟩, 1)]
  | 16 => [(⟨10, of_decide_eq_true rfl⟩, -1), (⟨21, of_decide_eq_true rfl⟩, 1), (⟨28, of_decide_eq_true rfl⟩, 1), (⟨35, of_decide_eq_true rfl⟩, -1), (⟨38, of_decide_eq_true rfl⟩, -1)]
  | 17 => [(⟨11, of_decide_eq_true rfl⟩, 1), (⟨22, of_decide_eq_true rfl⟩, 1), (⟨29, of_decide_eq_true rfl⟩, 1), (⟨36, of_decide_eq_true rfl⟩, -1), (⟨39, of_decide_eq_true rfl⟩, 1)]
  | 18 => [(⟨23, of_decide_eq_true rfl⟩, 1), (⟨30, of_decide_eq_true rfl⟩, 1), (⟨37, of_decide_eq_true rfl⟩, -1), (⟨38, of_decide_eq_true rfl⟩, 1), (⟨39, of_decide_eq_true rfl⟩, -1)]
  | 19 => [(⟨12, of_decide_eq_true rfl⟩, -1), (⟨31, of_decide_eq_true rfl⟩, 1), (⟨35, of_decide_eq_true rfl⟩, 1), (⟨40, of_decide_eq_true rfl⟩, -1)]
  | 20 => [(⟨5, of_decide_eq_true rfl⟩, 1), (⟨9, of_decide_eq_true rfl⟩, 1), (⟨12, of_decide_eq_true rfl⟩, 1), (⟨13, of_decide_eq_true rfl⟩, 1), (⟨32, of_decide_eq_true rfl⟩, 1), (⟨36, of_decide_eq_true rfl⟩, 1), (⟨40, of_decide_eq_true rfl⟩, 1), (⟨41, of_decide_eq_true rfl⟩, 1)]
  | 21 => [(⟨13, of_decide_eq_true rfl⟩, -1), (⟨37, of_decide_eq_true rfl⟩, 1), (⟨41, of_decide_eq_true rfl⟩, -1)]
  | 22 => [(⟨14, of_decide_eq_true rfl⟩, 1), (⟨24, of_decide_eq_true rfl⟩, -1), (⟨33, of_decide_eq_true rfl⟩, -1), (⟨40, of_decide_eq_true rfl⟩, -1), (⟨42, of_decide_eq_true rfl⟩, -1)]
  | 23 => [(⟨15, of_decide_eq_true rfl⟩, 1), (⟨25, of_decide_eq_true rfl⟩, -1), (⟨34, of_decide_eq_true rfl⟩, -1), (⟨38, of_decide_eq_true rfl⟩, -1), (⟨42, of_decide_eq_true rfl⟩, 1)]
  | _ => [(⟨16, of_decide_eq_true rfl⟩, -1), (⟨26, of_decide_eq_true rfl⟩, -1), (⟨39, of_decide_eq_true rfl⟩, 1), (⟨41, of_decide_eq_true rfl⟩, 1), (⟨42, of_decide_eq_true rfl⟩, -1)]

def bDir (e : Fin 25) : ℤ := match e.1 with
  | 2 => 5
  | 3 => -5
  | 5 => 5
  | 7 => -5
  | 10 => 5
  | 15 => 5
  | 20 => 5
  | _ => 0

def bdryList : List (Fin 25 × ℤ) := [(⟨2, of_decide_eq_true rfl⟩, 5), (⟨3, of_decide_eq_true rfl⟩, -5), (⟨5, of_decide_eq_true rfl⟩, 5), (⟨7, of_decide_eq_true rfl⟩, -5), (⟨10, of_decide_eq_true rfl⟩, 5), (⟨15, of_decide_eq_true rfl⟩, 5), (⟨20, of_decide_eq_true rfl⟩, 5)]

private theorem used_sym : ∀ u v : Fin 8, usedPair v u = usedPair u v := by decide +kernel
private theorem used_tri : ∀ t : Fin 43, usedPair (triIdx t).1 (triIdx t).2.1 = true ∧ usedPair (triIdx t).2.1 (triIdx t).2.2 = true ∧ usedPair (triIdx t).2.2 (triIdx t).1 = true := by decide +kernel
private theorem seg_diag : ∀ (u : Fin 8) (e : Fin 25), segInc u u e = 0 := by decide +kernel
private theorem seg_skew : ∀ (u v : Fin 8) (e : Fin 25), segInc v u e = -segInc u v e := by decide +kernel
private theorem direct_ok : ∀ (u v : Fin 8), (match directEdge u v with | none => true | some e0 => decide (edgeArr e0 = (u, v))) = true := by decide +kernel
private theorem tri_inc_ok : ∀ (t : Fin 43) (e : Fin 25), listWeight (edgeTerms e) t = sgn t * (segInc (triIdx t).1 (triIdx t).2.1 e + segInc (triIdx t).2.1 (triIdx t).2.2 e + segInc (triIdx t).2.2 (triIdx t).1 e) := by decide +kernel
private theorem bdry_list_ok : ∀ e : Fin 25, bDir e = listWeight bdryList e := by decide +kernel

set_option linter.unusedSimpArgs false in
private lemma edge_val_0 (x y : ℝ) :
    ((edgeTerms ⟨0, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨0, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_0 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_1 (x y : ℝ) :
    ((edgeTerms ⟨1, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨1, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_1 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_2 (x y : ℝ) :
    ((edgeTerms ⟨2, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨2, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_2 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_3 (x y : ℝ) :
    ((edgeTerms ⟨3, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨3, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_3 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_4 (x y : ℝ) :
    ((edgeTerms ⟨4, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨4, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_4 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_5 (x y : ℝ) :
    ((edgeTerms ⟨5, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨5, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_5 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_6 (x y : ℝ) :
    ((edgeTerms ⟨6, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨6, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_6 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_7 (x y : ℝ) :
    ((edgeTerms ⟨7, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨7, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_7 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_8 (x y : ℝ) :
    ((edgeTerms ⟨8, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨8, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_8 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_9 (x y : ℝ) :
    ((edgeTerms ⟨9, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨9, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_9 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_10 (x y : ℝ) :
    ((edgeTerms ⟨10, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨10, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_10 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_11 (x y : ℝ) :
    ((edgeTerms ⟨11, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨11, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_11 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_12 (x y : ℝ) :
    ((edgeTerms ⟨12, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨12, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_12 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_13 (x y : ℝ) :
    ((edgeTerms ⟨13, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨13, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_13 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_14 (x y : ℝ) :
    ((edgeTerms ⟨14, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨14, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_14 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_15 (x y : ℝ) :
    ((edgeTerms ⟨15, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨15, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_15 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_16 (x y : ℝ) :
    ((edgeTerms ⟨16, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨16, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_16 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_17 (x y : ℝ) :
    ((edgeTerms ⟨17, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨17, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_17 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_18 (x y : ℝ) :
    ((edgeTerms ⟨18, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨18, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_18 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_19 (x y : ℝ) :
    ((edgeTerms ⟨19, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨19, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_19 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_20 (x y : ℝ) :
    ((edgeTerms ⟨20, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨20, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_20 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_21 (x y : ℝ) :
    ((edgeTerms ⟨21, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨21, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_21 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_22 (x y : ℝ) :
    ((edgeTerms ⟨22, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨22, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_22 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_23 (x y : ℝ) :
    ((edgeTerms ⟨23, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨23, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_23 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_24 (x y : ℝ) :
    ((edgeTerms ⟨24, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨24, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_24 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]

set_option linter.unusedSimpArgs false in
private lemma edge_balance {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (F : E → E → ℝ) (hF : PathLaw F) :
    ∑ t : Fin 43, (sgn t : ℝ) * val x y (CPoly t) *
        circulation F (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 =
      (5 : ℝ) * val x y WPoly * boundary F O (B 1) (C 1 (uMid x y)) (D 1 (vMid y)) (E₀ 1) := by
  have hskew : ∀ a b, F b a = -F a b := fun a b => by linarith only [hF.1 a b]
  have hval_nil : val x y [] = 0 := rfl
  have hb := bounds_Mid hx hy
  have hv1 : vMid y < 1 := (vMid_lt_half hy).trans (by norm_num)
  have hsy_gt := sy_gt_one_add_u (uMid_pos hx hy) (uMid_lt_one hx hy) (vMid_pos hy) hv1
  have h5_seg : pt x y 5 ∈ segment ℝ (pt x y 0) (pt x y 1) := by
    refine ⟨1 - (sx (uMid x y) (vMid y) - 1 - vMid y), sx (uMid x y) (vMid y) - 1 - vMid y, by linarith, by linarith, by ring, ?_⟩
    ext j; fin_cases j <;> simp [pt, O, B, xy, PiLp.add_apply, PiLp.smul_apply]
  have h6_seg : pt x y 6 ∈ segment ℝ (pt x y 0) (pt x y 4) := by
    refine ⟨1 - (sy (uMid x y) (vMid y) - 1 - uMid x y), sy (uMid x y) (vMid y) - 1 - uMid x y, by linarith, by linarith, by ring, ?_⟩
    ext j; fin_cases j <;> simp [pt, O, E₀, xy, PiLp.add_apply, PiLp.smul_apply]
  have hsub01 := hF.2 (pt x y 0) (pt x y 1) (pt x y 5) h5_seg
  have hsub04 := hF.2 (pt x y 0) (pt x y 4) (pt x y 6) h6_seg
  let edgeF : Fin 25 → ℝ := fun e => F (pt x y (edgeArr e).1) (pt x y (edgeArr e).2)
  have hseg : ∀ u v : Fin 8, usedPair u v = true → F (pt x y u) (pt x y v) = ∑ e : Fin 25, (segInc u v e : ℝ) * edgeF e := by
    refine hseg_of_sym (pt x y) edgeF segInc usedPair F hF used_sym seg_diag seg_skew fun u v huv hused => ?_
    cases hd : directEdge u v with
    | some e0 =>
      have hde := direct_ok u v; rw [hd] at hde
      have he_eq : edgeArr e0 = (u, v) := of_decide_eq_true hde
      rw [sum_single_edge edgeF e0 (segInc u v) (fun e => by simp [segInc, hd])]
      dsimp only [edgeF]; rw [he_eq]
    | none =>
      have hcases : (u = ⟨0, of_decide_eq_true rfl⟩ ∧ v = ⟨1, of_decide_eq_true rfl⟩) ∨ (u = ⟨0, of_decide_eq_true rfl⟩ ∧ v = ⟨4, of_decide_eq_true rfl⟩) := by
        revert u v huv hused hd; decide +kernel
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [sum_eq_list_sum edgeF (segInc ⟨0, of_decide_eq_true rfl⟩ ⟨1, of_decide_eq_true rfl⟩) [(⟨2, of_decide_eq_true rfl⟩, 1), (⟨7, of_decide_eq_true rfl⟩, -1)] (by decide +kernel)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeF, edgeArr, add_zero, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
        have s1 := hskew (pt x y 1) (pt x y 5); dsimp only [pt] at *; linarith only [hsub01, s1]
      · rw [sum_eq_list_sum edgeF (segInc ⟨0, of_decide_eq_true rfl⟩ ⟨4, of_decide_eq_true rfl⟩) [(⟨3, of_decide_eq_true rfl⟩, 1), (⟨20, of_decide_eq_true rfl⟩, -1)] (by decide +kernel)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeF, edgeArr, add_zero, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
        have s1 := hskew (pt x y 4) (pt x y 6); dsimp only [pt] at *; linarith only [hsub04, s1]
  have hedge : ∀ e : Fin 25, ((edgeTerms e).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir e : ℝ) * val x y WPoly := by
    intro e; fin_cases e
    · exact edge_val_0 x y
    · exact edge_val_1 x y
    · exact edge_val_2 x y
    · exact edge_val_3 x y
    · exact edge_val_4 x y
    · exact edge_val_5 x y
    · exact edge_val_6 x y
    · exact edge_val_7 x y
    · exact edge_val_8 x y
    · exact edge_val_9 x y
    · exact edge_val_10 x y
    · exact edge_val_11 x y
    · exact edge_val_12 x y
    · exact edge_val_13 x y
    · exact edge_val_14 x y
    · exact edge_val_15 x y
    · exact edge_val_16 x y
    · exact edge_val_17 x y
    · exact edge_val_18 x y
    · exact edge_val_19 x y
    · exact edge_val_20 x y
    · exact edge_val_21 x y
    · exact edge_val_22 x y
    · exact edge_val_23 x y
    · exact edge_val_24 x y
  have hbdry : ∑ e : Fin 25, (bDir e : ℝ) * edgeF e = (5 : ℝ) * boundary F (pt x y 0) (pt x y 1) (pt x y 2) (pt x y 3) (pt x y 4) := by
    rw [sum_eq_list_sum edgeF bDir bdryList bdry_list_ok]
    simp only [bdryList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeF, edgeArr, boundary, add_zero, Int.cast_ofNat, Int.cast_neg]
    have s40 := hskew (pt x y 0) (pt x y 4); have s15 := hskew (pt x y 1) (pt x y 5); have s46 := hskew (pt x y 4) (pt x y 6)
    dsimp only [pt] at hsub01 hsub04 s40 s15 s46 ⊢; linarith only [hsub01, hsub04, s40, s15, s46]
  change ∑ t : Fin 43, (sgn t : ℝ) * val x y (CPoly t) *
      circulation F (pt x y (triIdx t).1) (pt x y (triIdx t).2.1) (pt x y (triIdx t).2.2) =
    (5 : ℝ) * val x y WPoly * boundary F (pt x y 0) (pt x y 1) (pt x y 2) (pt x y 3) (pt x y 4)
  exact edge_balance_fast (pt x y) triIdx sgn CPoly WPoly edgeF _ segInc usedPair edgeTerms bDir F used_tri hseg tri_inc_ok hedge hbdry

theorem a2mid_open {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Published (Skew.beveled 1 (uMid x y) (vMid y)) 5 := by
  have hsz := bevel_size (uMid_pos hx hy) (uMid_lt_one hx hy) (vMid_pos hy) ((vMid_lt_half hy).trans (by norm_num))
  exact published_of_shared hsz.pent hsz.order.cycle hx.le hy.le (gScaleMid_pos hx hy)
    (Xblk x y) (Yblk x y) (Zblk x y) (Xblk_mem hx hy) (Yblk_mem hx hy) (Zblk_mem hx hy)
    MPoly TrPoly M_nn M_row M_col (triPts x y) sgn sgn_pm DPoly CPoly
    (det_tri hx hy) (D_ne hx hy) slot slot_none_zero (det_slot_ne hx hy)
    circ_slot_eq agg_ok WPoly (val_pos_of_anyPos hx hy WPoly W_nn W_pos_b) (edge_balance hx hy)

private lemma sx_inj_u {u₁ u₂ v : ℝ} (hu₁ : 0 < u₁) (hu₁1 : u₁ < 1) (hu₂ : 0 < u₂) (hu₂1 : u₂ < 1)
    (hv : 0 < v) (hv1 : v < 1) (h : sx u₁ v = sx u₂ v) : u₁ = u₂ := by
  have hD1 := denUV_pos hu₁ hu₁1 hv hv1
  have hD2 := denUV_pos hu₂ hu₂1 hv hv1
  have hfx : fx u₁ v = fx u₂ v := by unfold sx at h; linarith
  unfold fx at hfx
  rw [div_eq_div_iff hD1.ne' hD2.ne'] at hfx
  have hfac : (u₁ - u₂) * (1 - v) * (1 + 2 * v) = 0 := by
    unfold denUV at hfx; linarith [show (u₁ + v ^ 2 * (1 - u₁)) * (1 + u₂ + v - u₂ * v) - (u₂ + v ^ 2 * (1 - u₂)) * (1 + u₁ + v - u₁ * v) = (u₁ - u₂) * (1 - v) * (1 + 2 * v) by ring]
  have hp1 : 0 < 1 - v := sub_pos.mpr hv1
  have hp2 : 0 < 1 + 2 * v := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · rcases mul_eq_zero.mp h1 with h3 | h4 <;> linarith
  · linarith

theorem five_a2mid_open {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv_lo : 6 / 25 < v) (hv_hi : v < 1 / 2)
    (hlo : 2 + (v - 6 / 25) / 2 < sx u v) (hhi : sx u v < 2 + v) : Published (Skew.beveled 1 u v) 5 := by
  let y : ℝ := (50 * v - 12) / (25 - 50 * v)
  have hy : 0 < y := div_pos (by linarith) (by linarith)
  have hv_eq : vMid y = v := by
    have h1 : 25 - 50 * v ≠ 0 := by linarith
    have h1y : 50 * (1 + y) ≠ 0 := by positivity
    have hy_mul : y * (25 - 50 * v) = 50 * v - 12 := by dsimp [y]; field_simp [h1]
    unfold vMid; rw [div_eq_iff h1y]
    calc 12 + 25 * y = 50 * v + (25 * y - (50 * v - 12)) := by ring
      _ = 50 * v + (25 * y - y * (25 - 50 * v)) := by rw [← hy_mul]
      _ = v * (50 * (1 + y)) := by ring
  let x : ℝ := (sx u v - (2 + (v - 6 / 25) / 2)) / (2 + v - sx u v)
  have hx : 0 < x := div_pos (by linarith) (by linarith)
  have hsx_eq : sx (uMid x y) v = sx u v := by
    rw [← hv_eq, sxMid_eq_div hx hy]
    have hr := (rMid_pos hx hy).ne'
    have hid : sxRMid x y / rMid x y = (2 + (vMid y - 6 / 25) / 2 + x * (2 + vMid y)) / (1 + x) := by
      rw [vMid_eq_div hx hy]; have h1 : 1 + x ≠ 0 := by linarith
      have hok := Bi.verified _ _ sxMid_hid_ok x y; have ha : val x y [[1], [1]] = 1 + x := by simp [val, atR]
      have hb : val x y [[0], [1]] = x := by simp [val, atR]
      simp only [times_apply, plus_apply, val_scalePoly, ha, hb, Int.cast_ofNat] at hok; change 50 * sxRMid x y * (1 + x) = (94 * rMid x y + 25 * vRMid x y) + x * (100 * rMid x y + 50 * vRMid x y) at hok; field_simp [hr, h1]; linear_combination hok
    have hb : 2 + v - sx u v ≠ 0 := by linarith
    have hx_mul : x * (2 + v - sx u v) = sx u v - (2 + (v - 6 / 25) / 2) := by dsimp [x]; field_simp [hb]
    have h1x : 1 + x ≠ 0 := by linarith
    rw [hid, hv_eq, div_eq_iff h1x]
    calc 2 + (v - 6 / 25) / 2 + x * (2 + v)
        = sx u v + (x * (2 + v) - (sx u v - (2 + (v - 6 / 25) / 2))) := by ring
      _ = sx u v + (x * (2 + v) - x * (2 + v - sx u v)) := by rw [← hx_mul]
      _ = sx u v * (1 + x) := by ring
  have hu_eq : uMid x y = u := sx_inj_u (uMid_pos hx hy) (uMid_lt_one hx hy) hu hu1 (by linarith) (hv_hi.trans (by norm_num)) hsx_eq
  simpa [hu_eq, hv_eq] using a2mid_open hx hy

theorem five_a2mid {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv_lo : 6 / 25 ≤ v) (hv_hi : v ≤ 1 / 2)
    (hlo : 2 + (v - 6 / 25) / 2 ≤ sx u v) (hhi : sx u v ≤ 2 + v) : Published (Skew.beveled 1 u v) 5 := by
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < 1 ∧ 6 / 25 < p.2 ∧ p.2 < 1 / 2 ∧ 2 + (p.2 - 6 / 25) / 2 < sx p.1 p.2 ∧ sx p.1 p.2 < 2 + p.2}
  refine bevel_closure (S := S) (fun p hp => ⟨hp.1, hp.2.1, by linarith [hp.2.2.1], hp.2.2.2.1.trans (by norm_num),
    five_a2mid_open hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2⟩) hu hu1 (by linarith) (hv_hi.trans_lt (by norm_num)) ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hv0 : 0 < v := by linarith
  have hv1 : v < 1 := hv_hi.trans_lt (by norm_num)
  have hu_cont : ContinuousAt (fun p : ℝ × ℝ => ((3 * p.1 - 5) * (1 + p.2) - 5 * p.2 ^ 2) / ((1 - p.2) * (5 * (1 + p.2) - (3 * p.1 - 5)))) (sx u v, v) := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    have h1 : 1 - v ≠ 0 := by linarith
    have h2 : 5 * (1 + v) - (3 * sx u v - 5) ≠ 0 := by linarith
    exact mul_ne_zero h1 h2
  have hu_at : ((3 * sx u v - 5) * (1 + v) - 5 * v ^ 2) / ((1 - v) * (5 * (1 + v) - (3 * sx u v - 5))) = u := by
    have hD := (denUV_pos hu hu1 hv0 hv1).ne'
    have h1 : 1 - v ≠ 0 := by linarith
    have h2 : 5 * (1 + v) - (3 * sx u v - 5) ≠ 0 := by linarith
    rw [div_eq_iff (mul_ne_zero h1 h2)]
    unfold sx fx; field_simp [hD]; unfold denUV; ring
  rw [Metric.continuousAt_iff] at hu_cont
  obtain ⟨δ0, hδ0, hball⟩ := hu_cont (min ε (min u (1 - u)) / 2) (by positivity)
  -- Move v slightly toward 37/100 (midpoint of 6/25=0.24 and 1/2=0.5), and s slightly toward midpoint of (lo, hi)!
  let t : ℝ := min (min (δ0 / 4) (ε / 2)) (1 / 4)
  have ht : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have ht1 : t ≤ 1 / 4 := min_le_right _ _
  have ht_d : t ≤ δ0 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have ht_e : t ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
  let v' : ℝ := (1 - t) * v + t * (37 / 100)
  have hv'lo : 6 / 25 < v' := by dsimp [v']; nlinarith only [hv_lo, ht, ht1]
  have hv'hi : v' < 1 / 2 := by dsimp [v']; nlinarith only [hv_hi, ht, ht1]
  let s' : ℝ := (1 - t) * sx u v + t * (2 + 7 / 25)
  have hs'lo : 2 + (v' - 6 / 25) / 2 < s' := by dsimp [s', v']; nlinarith only [hlo, ht, ht1]
  have hs'hi : s' < 2 + v' := by dsimp [s', v']; nlinarith only [hhi, ht, ht1]
  have hdist_v : |v' - v| < δ0 := by
    have : v' - v = t * (37 / 100 - v) := by dsimp [v']; ring
    rw [this, abs_mul, abs_of_pos ht]
    have hab : |37 / 100 - v| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith only [ht, ht_d, hab, hδ0]
  have hdist_s : |s' - sx u v| < δ0 := by
    have : s' - sx u v = t * (2 + 7 / 25 - sx u v) := by dsimp [s']; ring
    rw [this, abs_mul, abs_of_pos ht]
    have hab : |2 + 7 / 25 - sx u v| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith only [ht, ht_d, hab, hδ0]
  have hdist_p : dist (s', v') (sx u v, v) < δ0 := by
    rw [Prod.dist_eq, max_lt_iff]; exact ⟨by rw [Real.dist_eq]; exact hdist_s, by rw [Real.dist_eq]; exact hdist_v⟩
  let u' : ℝ := ((3 * s' - 5) * (1 + v') - 5 * v' ^ 2) / ((1 - v') * (5 * (1 + v') - (3 * s' - 5)))
  have hu'_dist : |u' - u| < min ε (min u (1 - u)) / 2 := by
    simpa [u', hu_at, Real.dist_eq] using hball hdist_p
  have hu'0 : 0 < u' := by
    have hm : min ε (min u (1 - u)) / 2 ≤ u / 2 := by linarith [(min_le_right ε (min u (1 - u))).trans (min_le_left u (1 - u))]
    linarith [(abs_lt.mp hu'_dist).1]
  have hu'1 : u' < 1 := by
    have hm : min ε (min u (1 - u)) / 2 ≤ (1 - u) / 2 := by linarith [(min_le_right ε (min u (1 - u))).trans (min_le_right u (1 - u))]
    linarith [(abs_lt.mp hu'_dist).2]
  have hsx' : sx u' v' = s' := by
    have hv'0 : 0 < v' := by linarith
    have hv'1 : v' < 1 := hv'hi.trans (by norm_num)
    have hD' := (denUV_pos hu'0 hu'1 hv'0 hv'1).ne'
    have h1 : 1 - v' ≠ 0 := by linarith
    have h2 : 5 * (1 + v') - (3 * s' - 5) ≠ 0 := by linarith
    have hmul : denUV u' v' * (3 * (sx u' v' - s')) = 0 := by
      rw [sx, fx]; field_simp [hD']; dsimp [u']; unfold denUV; field_simp [h1, h2]; ring
    have h0 := (mul_eq_zero.mp hmul).resolve_left hD'
    linarith
  refine ⟨(u', v'), ⟨hu'0, hu'1, hv'lo, hv'hi, by rwa [hsx'], by rwa [hsx']⟩, ?_⟩
  rw [dist_comm, Prod.dist_eq, max_lt_iff]; dsimp only
  constructor
  · rw [Real.dist_eq]; linarith [min_le_left ε (min u (1 - u))]
  · rw [Real.dist_eq]
    have : v' - v = t * (37 / 100 - v) := by dsimp [v']; ring
    rw [this, abs_mul, abs_of_pos ht]
    have hab : |37 / 100 - v| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith only [ht, ht_e, hab, hε]

end PentMix.Table.Param.SkewFiveA2Mid
