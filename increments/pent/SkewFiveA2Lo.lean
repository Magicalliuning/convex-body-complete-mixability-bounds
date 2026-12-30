import SkewFiveA2LoData
import SkewFiveFast

/-! End-to-end proof of 5-copy complete mixability for Region A2Lo (`0 < v ≤ 6/25, 2 ≤ sx u v ≤ 2 + v`). -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.SkewFiveA2Lo
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open PentMix.Table.Param.SkewOut PentMix.Table.Param.SkewFive
open PentMix.Table.Param.SkewFiveFast
open PentMix.Table.Param.Bi PentMix.Table.Param.Birkhoff Normalize

def rP : Poly := [[1562500, 7093750, 11838750, 8592250, 2284750], [3125000, 13906250, 22766250, 16238150, 4253150], [1562500, 6812500, 10927500, 7645900, 1968400]]
def uRP : Poly := [[390625, 1843750, 3120000, 2217250, 550375], [781250, 3968750, 7286250, 5715650, 1616900], [390625, 2125000, 4166250, 3498400, 1066525]]
def vRP : Poly := [[0, 375000, 1327500, 1513800, 548340], [0, 750000, 2587500, 2876400, 1020756], [0, 375000, 1260000, 1362600, 472416]]
def sxRP : Poly := [[3125000, 14187500, 23677500, 17184500, 4569500], [6250000, 28187500, 46860000, 33990100, 9054640], [3125000, 14000000, 23115000, 16654400, 4409216]]
def syRP : Poly := [[2734375, 12906250, 22312500, 16708750, 4568125], [5468750, 25531250, 43578750, 32168750, 8652500], [2734375, 12625000, 21333750, 15643600, 4200475]]
def gNumP : Poly := [[1]]
def gDenP : Poly := [[39062500, 235156250, 558437500, 652840000, 375032000, 84535750], [117187500, 698437500, 1642125000, 1901145000, 1082172300, 241902300], [117187500, 691406250, 1608937500, 1843770000, 1039248600, 230197350], [39062500, 228125000, 525250000, 595465000, 332108300, 72830800]]

def rLo (x y : ℝ) : ℝ := val x y rP
def uRLo (x y : ℝ) : ℝ := val x y uRP
def vRLo (x y : ℝ) : ℝ := val x y vRP
def sxRLo (x y : ℝ) : ℝ := val x y sxRP
def syRLo (x y : ℝ) : ℝ := val x y syRP
def gNumLo : ℝ := 1
def gDenLo (x y : ℝ) : ℝ := val x y gDenP
def gScaleLo (x y : ℝ) : ℝ := gNumLo / gDenLo x y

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
lemma rLo_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < rLo x y := val_pos_of_anyPos hx hy rP rP_nn rP_pos_b
lemma gDenLo_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < gDenLo x y := val_pos_of_anyPos hx hy gDenP gDenP_nn gDenP_pos_b
lemma gScaleLo_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < gScaleLo x y := div_pos one_pos (gDenLo_pos hx hy)

def uLo (x y : ℝ) : ℝ := uRLo x y / rLo x y
def vLo (y : ℝ) : ℝ := 6 * y / (25 * (1 + y))
lemma uLo_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < uLo x y := div_pos (val_pos_of_anyPos hx hy uRP uRP_nn uRP_pos_b) (rLo_pos hx hy)
lemma uLo_lt_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : uLo x y < 1 := by
  unfold uLo; rw [div_lt_one (rLo_pos hx hy)]
  have h := val_pos_of_anyPos hx hy (subP rP uRP) r_sub_uR_nn r_sub_uR_pos_b
  rw [val_subP] at h; change 0 < rLo x y - uRLo x y at h; linarith
lemma vLo_pos {y : ℝ} (hy : 0 < y) : 0 < vLo y := by unfold vLo; positivity
lemma vLo_lt_6d25 {y : ℝ} (hy : 0 < y) : vLo y < 6 / 25 := by unfold vLo; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
private theorem vLo_div_ok : Bi.eq (times [[0, 6]] rP) (times [[25, 25]] vRP) = true := by decide +kernel
private lemma vLo_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : vLo y = vRLo x y / rLo x y := by
  have h := Bi.verified _ _ vLo_div_ok x y
  have h1 : val x y [[0, 6]] = 6 * y := by simp [val, atR]; ring
  have h2 : val x y [[25, 25]] = 25 * (1 + y) := by simp [val, atR]; ring
  rw [times_apply, times_apply, h1, h2] at h
  have hr : val x y rP ≠ 0 := (rLo_pos hx hy).ne'; have hd : 25 * (1 + y) ≠ 0 := by positivity
  unfold vLo vRLo rLo; rw [div_eq_div_iff hd hr]; linear_combination h
private theorem sxLo_ok : Bi.eq (scalePoly 3 (times sxRP (denPoly rP uRP vRP))) (scalePoly 5 (plus (times rP (denPoly rP uRP vRP)) (plus (times uRP (times rP rP)) (times (times vRP vRP) (subP rP uRP))))) = true := by decide +kernel
private theorem syLo_ok : Bi.eq (scalePoly 3 (times syRP (denPoly rP uRP vRP))) (scalePoly 5 (plus (times rP (denPoly rP uRP vRP)) (plus (times vRP (times rP rP)) (times (times uRP uRP) (subP rP vRP))))) = true := by decide +kernel
private lemma sxLo_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : sx (uLo x y) (vLo y) = sxRLo x y / rLo x y := by
  rw [vLo_eq_div hx hy]; unfold uLo
  exact sx_eq_div_of_poly rP uRP vRP sxRP (rLo_pos hx hy) (uLo_pos hx hy) (uLo_lt_one hx hy) (by change 0 < vRLo x y / rLo x y; rw [← vLo_eq_div hx hy]; exact vLo_pos hy) (by change vRLo x y / rLo x y < 1; rw [← vLo_eq_div hx hy]; exact (vLo_lt_6d25 hy).trans (by norm_num)) sxLo_ok
private lemma syLo_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : sy (uLo x y) (vLo y) = syRLo x y / rLo x y := by
  rw [vLo_eq_div hx hy]; unfold uLo
  exact sy_eq_div_of_poly rP uRP vRP syRP (rLo_pos hx hy) (uLo_pos hx hy) (uLo_lt_one hx hy) (by change 0 < vRLo x y / rLo x y; rw [← vLo_eq_div hx hy]; exact vLo_pos hy) (by change vRLo x y / rLo x y < 1; rw [← vLo_eq_div hx hy]; exact (vLo_lt_6d25 hy).trans (by norm_num)) syLo_ok
private theorem sxLo_hid_ok : Bi.eq (times sxRP [[1], [1]]) (plus (scalePoly 2 rP) (times [[0], [1]] (plus (scalePoly 2 rP) vRP))) = true := by decide +kernel
private theorem b1_Lo_nn : nn (subP sxRP (scalePoly 2 rP)) = true := by decide +kernel
private theorem b2_Lo_nn : nn (subP (plus (scalePoly 2 rP) vRP) sxRP) = true := by decide +kernel
private theorem b3_Lo_nn : nn (subP (plus (scalePoly 2 rP) uRP) syRP) = true := by decide +kernel
private theorem b4_Lo_nn : nn (subP uRP vRP) = true := by decide +kernel
private theorem b4_Lo_pos : anyPos (subP uRP vRP) = true := by decide +kernel
lemma vLo_lt_uLo {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : vLo y < uLo x y := by
  rw [vLo_eq_div hx hy]; unfold uLo; rw [div_lt_div_iff_of_pos_right (rLo_pos hx hy)]
  have h := val_pos_of_anyPos hx hy (subP uRP vRP) b4_Lo_nn b4_Lo_pos
  rw [val_subP] at h; change 0 < uRLo x y - vRLo x y at h; linarith
lemma bounds_Lo {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 2 ≤ sx (uLo x y) (vLo y) ∧ sx (uLo x y) (vLo y) ≤ 2 + vLo y := by
  rw [sxLo_eq_div hx hy, vLo_eq_div hx hy]; have hr := rLo_pos hx hy; constructor
  · have h := Bi.nonneg _ b1_Lo_nn hx.le hy.le; simp only [val_subP, val_scalePoly, Int.cast_ofNat] at h
    change 0 ≤ sxRLo x y - 2 * rLo x y at h; rw [le_div_iff₀ hr]; linarith
  · have h := Bi.nonneg _ b2_Lo_nn hx.le hy.le; simp only [val_subP, plus_apply, val_scalePoly, Int.cast_ofNat] at h
    change 0 ≤ 2 * rLo x y + vRLo x y - sxRLo x y at h; rw [div_le_iff₀ hr]; nlinarith [div_mul_cancel₀ (vRLo x y) hr.ne']

def pt (x y : ℝ) : Fin 8 → E
  | 0 => O
  | 1 => B 1
  | 2 => C 1 (uLo x y)
  | 3 => D 1 (vLo y)
  | 4 => E₀ 1
  | 5 => xy (sx (uLo x y) (vLo y) - 1 - vLo y) 0
  | 6 => xy 0 (sy (uLo x y) (vLo y) - 1 - uLo x y)
  | 7 => xy (sx (uLo x y) (vLo y) - 2) (sy (uLo x y) (vLo y) - 1 - uLo x y)

def triA (t : Fin 51) : Fin 8 := match t.1 with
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
  | 17 => ⟨0, of_decide_eq_true rfl⟩
  | 18 => ⟨1, of_decide_eq_true rfl⟩
  | 19 => ⟨1, of_decide_eq_true rfl⟩
  | 20 => ⟨1, of_decide_eq_true rfl⟩
  | 21 => ⟨1, of_decide_eq_true rfl⟩
  | 22 => ⟨1, of_decide_eq_true rfl⟩
  | 23 => ⟨1, of_decide_eq_true rfl⟩
  | 24 => ⟨1, of_decide_eq_true rfl⟩
  | 25 => ⟨1, of_decide_eq_true rfl⟩
  | 26 => ⟨1, of_decide_eq_true rfl⟩
  | 27 => ⟨1, of_decide_eq_true rfl⟩
  | 28 => ⟨1, of_decide_eq_true rfl⟩
  | 29 => ⟨1, of_decide_eq_true rfl⟩
  | 30 => ⟨1, of_decide_eq_true rfl⟩
  | 31 => ⟨1, of_decide_eq_true rfl⟩
  | 32 => ⟨2, of_decide_eq_true rfl⟩
  | 33 => ⟨2, of_decide_eq_true rfl⟩
  | 34 => ⟨2, of_decide_eq_true rfl⟩
  | 35 => ⟨2, of_decide_eq_true rfl⟩
  | 36 => ⟨2, of_decide_eq_true rfl⟩
  | 37 => ⟨2, of_decide_eq_true rfl⟩
  | 38 => ⟨2, of_decide_eq_true rfl⟩
  | 39 => ⟨2, of_decide_eq_true rfl⟩
  | 40 => ⟨2, of_decide_eq_true rfl⟩
  | 41 => ⟨2, of_decide_eq_true rfl⟩
  | 42 => ⟨3, of_decide_eq_true rfl⟩
  | 43 => ⟨3, of_decide_eq_true rfl⟩
  | 44 => ⟨3, of_decide_eq_true rfl⟩
  | 45 => ⟨3, of_decide_eq_true rfl⟩
  | 46 => ⟨3, of_decide_eq_true rfl⟩
  | 47 => ⟨4, of_decide_eq_true rfl⟩
  | 48 => ⟨4, of_decide_eq_true rfl⟩
  | 49 => ⟨4, of_decide_eq_true rfl⟩
  | _ => ⟨5, of_decide_eq_true rfl⟩
def triB (t : Fin 51) : Fin 8 := match t.1 with
  | 0 => ⟨1, of_decide_eq_true rfl⟩
  | 1 => ⟨1, of_decide_eq_true rfl⟩
  | 2 => ⟨1, of_decide_eq_true rfl⟩
  | 3 => ⟨1, of_decide_eq_true rfl⟩
  | 4 => ⟨1, of_decide_eq_true rfl⟩
  | 5 => ⟨2, of_decide_eq_true rfl⟩
  | 6 => ⟨2, of_decide_eq_true rfl⟩
  | 7 => ⟨2, of_decide_eq_true rfl⟩
  | 8 => ⟨2, of_decide_eq_true rfl⟩
  | 9 => ⟨2, of_decide_eq_true rfl⟩
  | 10 => ⟨3, of_decide_eq_true rfl⟩
  | 11 => ⟨3, of_decide_eq_true rfl⟩
  | 12 => ⟨3, of_decide_eq_true rfl⟩
  | 13 => ⟨4, of_decide_eq_true rfl⟩
  | 14 => ⟨4, of_decide_eq_true rfl⟩
  | 15 => ⟨5, of_decide_eq_true rfl⟩
  | 16 => ⟨5, of_decide_eq_true rfl⟩
  | 17 => ⟨6, of_decide_eq_true rfl⟩
  | 18 => ⟨2, of_decide_eq_true rfl⟩
  | 19 => ⟨2, of_decide_eq_true rfl⟩
  | 20 => ⟨2, of_decide_eq_true rfl⟩
  | 21 => ⟨2, of_decide_eq_true rfl⟩
  | 22 => ⟨2, of_decide_eq_true rfl⟩
  | 23 => ⟨3, of_decide_eq_true rfl⟩
  | 24 => ⟨3, of_decide_eq_true rfl⟩
  | 25 => ⟨3, of_decide_eq_true rfl⟩
  | 26 => ⟨3, of_decide_eq_true rfl⟩
  | 27 => ⟨4, of_decide_eq_true rfl⟩
  | 28 => ⟨4, of_decide_eq_true rfl⟩
  | 29 => ⟨5, of_decide_eq_true rfl⟩
  | 30 => ⟨5, of_decide_eq_true rfl⟩
  | 31 => ⟨6, of_decide_eq_true rfl⟩
  | 32 => ⟨3, of_decide_eq_true rfl⟩
  | 33 => ⟨3, of_decide_eq_true rfl⟩
  | 34 => ⟨3, of_decide_eq_true rfl⟩
  | 35 => ⟨3, of_decide_eq_true rfl⟩
  | 36 => ⟨4, of_decide_eq_true rfl⟩
  | 37 => ⟨4, of_decide_eq_true rfl⟩
  | 38 => ⟨4, of_decide_eq_true rfl⟩
  | 39 => ⟨5, of_decide_eq_true rfl⟩
  | 40 => ⟨5, of_decide_eq_true rfl⟩
  | 41 => ⟨6, of_decide_eq_true rfl⟩
  | 42 => ⟨4, of_decide_eq_true rfl⟩
  | 43 => ⟨4, of_decide_eq_true rfl⟩
  | 44 => ⟨4, of_decide_eq_true rfl⟩
  | 45 => ⟨5, of_decide_eq_true rfl⟩
  | 46 => ⟨6, of_decide_eq_true rfl⟩
  | 47 => ⟨5, of_decide_eq_true rfl⟩
  | 48 => ⟨5, of_decide_eq_true rfl⟩
  | 49 => ⟨6, of_decide_eq_true rfl⟩
  | _ => ⟨6, of_decide_eq_true rfl⟩
def triC (t : Fin 51) : Fin 8 := match t.1 with
  | 0 => ⟨2, of_decide_eq_true rfl⟩
  | 1 => ⟨3, of_decide_eq_true rfl⟩
  | 2 => ⟨4, of_decide_eq_true rfl⟩
  | 3 => ⟨6, of_decide_eq_true rfl⟩
  | 4 => ⟨7, of_decide_eq_true rfl⟩
  | 5 => ⟨3, of_decide_eq_true rfl⟩
  | 6 => ⟨4, of_decide_eq_true rfl⟩
  | 7 => ⟨5, of_decide_eq_true rfl⟩
  | 8 => ⟨6, of_decide_eq_true rfl⟩
  | 9 => ⟨7, of_decide_eq_true rfl⟩
  | 10 => ⟨4, of_decide_eq_true rfl⟩
  | 11 => ⟨5, of_decide_eq_true rfl⟩
  | 12 => ⟨6, of_decide_eq_true rfl⟩
  | 13 => ⟨5, of_decide_eq_true rfl⟩
  | 14 => ⟨7, of_decide_eq_true rfl⟩
  | 15 => ⟨6, of_decide_eq_true rfl⟩
  | 16 => ⟨7, of_decide_eq_true rfl⟩
  | 17 => ⟨7, of_decide_eq_true rfl⟩
  | 18 => ⟨3, of_decide_eq_true rfl⟩
  | 19 => ⟨4, of_decide_eq_true rfl⟩
  | 20 => ⟨5, of_decide_eq_true rfl⟩
  | 21 => ⟨6, of_decide_eq_true rfl⟩
  | 22 => ⟨7, of_decide_eq_true rfl⟩
  | 23 => ⟨4, of_decide_eq_true rfl⟩
  | 24 => ⟨5, of_decide_eq_true rfl⟩
  | 25 => ⟨6, of_decide_eq_true rfl⟩
  | 26 => ⟨7, of_decide_eq_true rfl⟩
  | 27 => ⟨5, of_decide_eq_true rfl⟩
  | 28 => ⟨6, of_decide_eq_true rfl⟩
  | 29 => ⟨6, of_decide_eq_true rfl⟩
  | 30 => ⟨7, of_decide_eq_true rfl⟩
  | 31 => ⟨7, of_decide_eq_true rfl⟩
  | 32 => ⟨4, of_decide_eq_true rfl⟩
  | 33 => ⟨5, of_decide_eq_true rfl⟩
  | 34 => ⟨6, of_decide_eq_true rfl⟩
  | 35 => ⟨7, of_decide_eq_true rfl⟩
  | 36 => ⟨5, of_decide_eq_true rfl⟩
  | 37 => ⟨6, of_decide_eq_true rfl⟩
  | 38 => ⟨7, of_decide_eq_true rfl⟩
  | 39 => ⟨6, of_decide_eq_true rfl⟩
  | 40 => ⟨7, of_decide_eq_true rfl⟩
  | 41 => ⟨7, of_decide_eq_true rfl⟩
  | 42 => ⟨5, of_decide_eq_true rfl⟩
  | 43 => ⟨6, of_decide_eq_true rfl⟩
  | 44 => ⟨7, of_decide_eq_true rfl⟩
  | 45 => ⟨7, of_decide_eq_true rfl⟩
  | 46 => ⟨7, of_decide_eq_true rfl⟩
  | 47 => ⟨6, of_decide_eq_true rfl⟩
  | 48 => ⟨7, of_decide_eq_true rfl⟩
  | 49 => ⟨7, of_decide_eq_true rfl⟩
  | _ => ⟨7, of_decide_eq_true rfl⟩
def triPts (x y : ℝ) (t : Fin 51) : E × E × E := (pt x y (triA t), pt x y (triB t), pt x y (triC t))


def pX (k : Fin 8) : Poly := match k.1 with
  | 0 => []
  | 1 => [[1562500, 7093750, 11838750, 8592250, 2284750], [3125000, 13906250, 22766250, 16238150, 4253150], [1562500, 6812500, 10927500, 7645900, 1968400]]
  | 2 => [[1562500, 7093750, 11838750, 8592250, 2284750], [3125000, 13906250, 22766250, 16238150, 4253150], [1562500, 6812500, 10927500, 7645900, 1968400]]
  | 3 => [[0, 375000, 1327500, 1513800, 548340], [0, 750000, 2587500, 2876400, 1020756], [0, 375000, 1260000, 1362600, 472416]]
  | 4 => []
  | 5 => [[1562500, 6718750, 10511250, 7078450, 1736410], [3125000, 13531250, 21506250, 14875550, 3780734], [1562500, 6812500, 10927500, 7645900, 1968400]]
  | 6 => []
  | _ => [[], [0, 375000, 1327500, 1513800, 548340], [0, 375000, 1260000, 1362600, 472416]]
def pY (k : Fin 8) : Poly := match k.1 with
  | 0 => []
  | 1 => []
  | 2 => [[390625, 1843750, 3120000, 2217250, 550375], [781250, 3968750, 7286250, 5715650, 1616900], [390625, 2125000, 4166250, 3498400, 1066525]]
  | 3 => [[1562500, 7093750, 11838750, 8592250, 2284750], [3125000, 13906250, 22766250, 16238150, 4253150], [1562500, 6812500, 10927500, 7645900, 1968400]]
  | 4 => [[1562500, 7093750, 11838750, 8592250, 2284750], [3125000, 13906250, 22766250, 16238150, 4253150], [1562500, 6812500, 10927500, 7645900, 1968400]]
  | 5 => []
  | 6 => [[781250, 3968750, 7353750, 5899250, 1733000], [1562500, 7656250, 13526250, 10214950, 2782450], [781250, 3687500, 6240000, 4499300, 1165550]]
  | _ => [[781250, 3968750, 7353750, 5899250, 1733000], [1562500, 7656250, 13526250, 10214950, 2782450], [781250, 3687500, 6240000, 4499300, 1165550]]
def detP (a b c : Fin 8) : Poly :=
  subP (times (subP (pX b) (pX a)) (subP (pY c) (pY a)))
    (times (subP (pY b) (pY a)) (subP (pX c) (pX a)))
def qFacP : Poly := [[62500, 191250, 190500, 61750], [62500, 180000, 170700, 53200]]
theorem rSq_ok : Bi.eq (times gNumP (times rP rP)) (times qFacP gDenP) = true := by decide +kernel
theorem det_poly_ok : ∀ t : Fin 51,
    Bi.eq (detP (triA t) (triB t) (triC t)) (times qFacP (scalePoly (sgn t) (DPoly t))) = true := by decide +kernel


private lemma r_eq_val (x y : ℝ) : val x y rP = rLo x y := rfl
private lemma gNum_eq_val (x y : ℝ) : val x y gNumP = gNumLo := by simp [gNumP, gNumLo, val, atR]
private lemma gDen_eq_val (x y : ℝ) : val x y gDenP = gDenLo x y := rfl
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
    pt x y k = xy (val x y (pX k) / rLo x y) (val x y (pY k) / rLo x y) := by
  have hr := (rLo_pos hx hy).ne'
  have hpx := Bi.verified _ _ (pX_ok k) x y
  have hpy := Bi.verified _ _ (pY_ok k) x y
  have hval_nil : val x y [] = 0 := rfl
  have hr' : val x y rP ≠ 0 := hr
  rw [hpx, hpy]
  fin_cases k
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxLo_eq_div hx hy])
    all_goals (try rw [syLo_eq_div hx hy])
    all_goals (try rw [vLo_eq_div hx hy])
    all_goals (try unfold uLo)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rLo, uRLo, vRLo, sxRLo, syRLo, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxLo_eq_div hx hy])
    all_goals (try rw [syLo_eq_div hx hy])
    all_goals (try rw [vLo_eq_div hx hy])
    all_goals (try unfold uLo)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rLo, uRLo, vRLo, sxRLo, syRLo, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxLo_eq_div hx hy])
    all_goals (try rw [syLo_eq_div hx hy])
    all_goals (try rw [vLo_eq_div hx hy])
    all_goals (try unfold uLo)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rLo, uRLo, vRLo, sxRLo, syRLo, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxLo_eq_div hx hy])
    all_goals (try rw [syLo_eq_div hx hy])
    all_goals (try rw [vLo_eq_div hx hy])
    all_goals (try unfold uLo)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rLo, uRLo, vRLo, sxRLo, syRLo, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxLo_eq_div hx hy])
    all_goals (try rw [syLo_eq_div hx hy])
    all_goals (try rw [vLo_eq_div hx hy])
    all_goals (try unfold uLo)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rLo, uRLo, vRLo, sxRLo, syRLo, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxLo_eq_div hx hy])
    all_goals (try rw [syLo_eq_div hx hy])
    all_goals (try rw [vLo_eq_div hx hy])
    all_goals (try unfold uLo)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rLo, uRLo, vRLo, sxRLo, syRLo, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxLo_eq_div hx hy])
    all_goals (try rw [syLo_eq_div hx hy])
    all_goals (try rw [vLo_eq_div hx hy])
    all_goals (try unfold uLo)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rLo, uRLo, vRLo, sxRLo, syRLo, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxLo_eq_div hx hy])
    all_goals (try rw [syLo_eq_div hx hy])
    all_goals (try rw [vLo_eq_div hx hy])
    all_goals (try unfold uLo)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rLo, uRLo, vRLo, sxRLo, syRLo, Int.cast_ofNat]; try field_simp [hr']; try ring)

private lemma det_tri {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : Fin 51) :
    det (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 =
      gScaleLo x y * ((sgn t : ℝ) * val x y (DPoly t)) := by
  have h1 := Bi.verified _ _ (det_poly_ok t) x y
  have h2 := Bi.verified _ _ rSq_ok x y
  simp only [detP, times_apply, val_subP, val_scalePoly] at h1
  simp only [times_apply, gNum_eq_val, r_eq_val, gDen_eq_val] at h2
  have hr := (rLo_pos hx hy).ne'
  have hg := (gDenLo_pos hx hy).ne'
  dsimp only [triPts]
  rw [pt_eq hx hy, pt_eq hx hy, pt_eq hx hy, det_xy_div hr, gScaleLo]
  field_simp [hr, hg]
  rw [h1]; linear_combination -((sgn t : ℝ) * val x y (DPoly t)) * h2

private lemma D_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : Fin 51) : val x y (DPoly t) ≠ 0 :=
  (val_pos_of_anyPos hx hy (DPoly t) (D_nn t) (D_pos_b t)).ne'
private lemma sgn_pm (t : Fin 51) : sgn t = 1 ∨ sgn t = -1 := by fin_cases t <;> simp [sgn]

def triIdx (t : Fin 51) : Fin 8 × Fin 8 × Fin 8 := (triA t, triB t, triC t)

def xIdx (r : Fin 15) (i : Fin 5) : Fin 8 := match r.1, i.1 with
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
  | 7, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 7, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 7, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 7, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 7, 4 => ⟨7, of_decide_eq_true rfl⟩
  | 8, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 8, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 8, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 8, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 8, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 9, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 9, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 9, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 9, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 9, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 10, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 10, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 10, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 10, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 10, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 11, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 11, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 11, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 11, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 11, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 12, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 12, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 12, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 12, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 12, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 13, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 13, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 13, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 13, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 13, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 14, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 14, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 14, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 14, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 14, 4 => ⟨6, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩

def yIdx (r : Fin 15) (i : Fin 5) : Fin 8 := match r.1, i.1 with
  | 0, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 0, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 0, 2 => ⟨7, of_decide_eq_true rfl⟩
  | 0, 3 => ⟨1, of_decide_eq_true rfl⟩
  | 0, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 1, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 1, 1 => ⟨6, of_decide_eq_true rfl⟩
  | 1, 2 => ⟨5, of_decide_eq_true rfl⟩
  | 1, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 1, 4 => ⟨3, of_decide_eq_true rfl⟩
  | 2, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 2, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 2, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 2, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 2, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 3, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 3, 1 => ⟨7, of_decide_eq_true rfl⟩
  | 3, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 3, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 3, 4 => ⟨1, of_decide_eq_true rfl⟩
  | 4, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 4, 1 => ⟨7, of_decide_eq_true rfl⟩
  | 4, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 4, 3 => ⟨1, of_decide_eq_true rfl⟩
  | 4, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 5, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 5, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 5, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 5, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 5, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 6, 0 => ⟨5, of_decide_eq_true rfl⟩
  | 6, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 6, 2 => ⟨6, of_decide_eq_true rfl⟩
  | 6, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 6, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 7, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 7, 1 => ⟨7, of_decide_eq_true rfl⟩
  | 7, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 7, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 7, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 8, 0 => ⟨5, of_decide_eq_true rfl⟩
  | 8, 1 => ⟨6, of_decide_eq_true rfl⟩
  | 8, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 8, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 8, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 9, 0 => ⟨5, of_decide_eq_true rfl⟩
  | 9, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 9, 2 => ⟨6, of_decide_eq_true rfl⟩
  | 9, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 9, 4 => ⟨2, of_decide_eq_true rfl⟩
  | 10, 0 => ⟨3, of_decide_eq_true rfl⟩
  | 10, 1 => ⟨6, of_decide_eq_true rfl⟩
  | 10, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 10, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 10, 4 => ⟨5, of_decide_eq_true rfl⟩
  | 11, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 11, 1 => ⟨0, of_decide_eq_true rfl⟩
  | 11, 2 => ⟨5, of_decide_eq_true rfl⟩
  | 11, 3 => ⟨6, of_decide_eq_true rfl⟩
  | 11, 4 => ⟨3, of_decide_eq_true rfl⟩
  | 12, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 12, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 12, 2 => ⟨5, of_decide_eq_true rfl⟩
  | 12, 3 => ⟨6, of_decide_eq_true rfl⟩
  | 12, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 13, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 13, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 13, 2 => ⟨6, of_decide_eq_true rfl⟩
  | 13, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 13, 4 => ⟨5, of_decide_eq_true rfl⟩
  | 14, 0 => ⟨5, of_decide_eq_true rfl⟩
  | 14, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 14, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 14, 3 => ⟨6, of_decide_eq_true rfl⟩
  | 14, 4 => ⟨0, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩

def zIdx (r : Fin 15) (i : Fin 5) : Fin 8 := match r.1, i.1 with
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
  | 7, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 7, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 7, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 7, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 7, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 8, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 8, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 8, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 8, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 8, 4 => ⟨7, of_decide_eq_true rfl⟩
  | 9, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 9, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 9, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 9, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 9, 4 => ⟨7, of_decide_eq_true rfl⟩
  | 10, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 10, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 10, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 10, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 10, 4 => ⟨7, of_decide_eq_true rfl⟩
  | 11, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 11, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 11, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 11, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 11, 4 => ⟨7, of_decide_eq_true rfl⟩
  | 12, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 12, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 12, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 12, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 12, 4 => ⟨7, of_decide_eq_true rfl⟩
  | 13, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 13, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 13, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 13, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 13, 4 => ⟨7, of_decide_eq_true rfl⟩
  | 14, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 14, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 14, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 14, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 14, 4 => ⟨7, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩

def Xblk (x y : ℝ) (r : Fin 15) (i : Fin 5) : E := pt x y (xIdx r i)
def Yblk (x y : ℝ) (r : Fin 15) (i : Fin 5) : E := pt x y (yIdx r i)
def Zblk (x y : ℝ) (r : Fin 15) (i : Fin 5) : E := pt x y (zIdx r i)

def baseCol0 : Fin 5 → Fin 8 := ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
def baseCol1 : Fin 5 → Fin 8 := ![⟨0, of_decide_eq_true rfl⟩, ⟨1, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩]

def XblkWhich (r : Fin 15) : Bool := match r.1 with
  | 0 => false
  | 1 => true
  | 2 => false
  | 3 => false
  | 4 => false
  | 5 => false
  | 6 => true
  | 7 => false
  | 8 => true
  | 9 => true
  | 10 => true
  | 11 => true
  | 12 => true
  | 13 => true
  | _ => true
def XblkPerm (r : Fin 15) (i : Fin 5) : Fin 5 := match r.1, i.1 with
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
  | 7, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 7, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 7, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 7, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 7, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 8, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 8, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 8, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 8, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 8, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 9, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 9, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 9, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 9, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 9, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 10, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 10, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 10, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 10, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 10, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 11, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 11, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 11, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 11, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 11, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 12, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 12, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 12, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 12, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 12, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 13, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 13, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 13, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 13, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 13, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 14, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 14, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 14, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 14, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 14, 4 => ⟨4, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩
private theorem Xblk_perm_inj : ∀ r : Fin 15, ∀ i j : Fin 5, XblkPerm r i = XblkPerm r j → i = j := by decide +kernel
private theorem Xblk_perm_eq : ∀ r : Fin 15, ∀ i : Fin 5, xIdx r i = (if XblkWhich r then baseCol0 else baseCol1) (XblkPerm r i) := by decide +kernel
private lemma Xblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 15) :
    Xblk x y r ∈ Slice5 (uLo x y) (vLo y) := by
  have hbnd := bounds_Lo hx hy
  have hbase := A2_ABCE_valid (uLo_pos hx hy) (uLo_lt_one hx hy) (vLo_pos hy)
    (vLo_lt_uLo hx hy) hbnd.1 hbnd.2
  have hb : (fun i => pt x y ((if XblkWhich r then baseCol0 else baseCol1) i)) ∈ Slice5 (uLo x y) (vLo y) := by
    cases hw : XblkWhich r <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · convert hbase.2 using 1; ext i; fin_cases i <;> rfl
    · convert hbase.1 using 1; ext i; fin_cases i <;> rfl
  exact slice5_of_perm (pt x y) _ (xIdx r) hb (XblkPerm r) (Xblk_perm_inj r) (Xblk_perm_eq r)

def YblkWhich (r : Fin 15) : Bool := match r.1 with
  | 0 => false
  | 1 => true
  | 2 => false
  | 3 => false
  | 4 => false
  | 5 => false
  | 6 => true
  | 7 => false
  | 8 => true
  | 9 => true
  | 10 => true
  | 11 => true
  | 12 => true
  | 13 => true
  | _ => true
def YblkPerm (r : Fin 15) (i : Fin 5) : Fin 5 := match r.1, i.1 with
  | 0, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 0, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 0, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 0, 3 => ⟨1, of_decide_eq_true rfl⟩
  | 0, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 1, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 1, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 1, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 1, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 1, 4 => ⟨2, of_decide_eq_true rfl⟩
  | 2, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 2, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 2, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 2, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 2, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 3, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 3, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 3, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 3, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 3, 4 => ⟨1, of_decide_eq_true rfl⟩
  | 4, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 4, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 4, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 4, 3 => ⟨1, of_decide_eq_true rfl⟩
  | 4, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 5, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 5, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 5, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 5, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 5, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 6, 0 => ⟨3, of_decide_eq_true rfl⟩
  | 6, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 6, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 6, 3 => ⟨1, of_decide_eq_true rfl⟩
  | 6, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 7, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 7, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 7, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 7, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 7, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 8, 0 => ⟨3, of_decide_eq_true rfl⟩
  | 8, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 8, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 8, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 8, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 9, 0 => ⟨3, of_decide_eq_true rfl⟩
  | 9, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 9, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 9, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 9, 4 => ⟨1, of_decide_eq_true rfl⟩
  | 10, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 10, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 10, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 10, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 10, 4 => ⟨3, of_decide_eq_true rfl⟩
  | 11, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 11, 1 => ⟨0, of_decide_eq_true rfl⟩
  | 11, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 11, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 11, 4 => ⟨2, of_decide_eq_true rfl⟩
  | 12, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 12, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 12, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 12, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 12, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 13, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 13, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 13, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 13, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 13, 4 => ⟨3, of_decide_eq_true rfl⟩
  | 14, 0 => ⟨3, of_decide_eq_true rfl⟩
  | 14, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 14, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 14, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 14, 4 => ⟨0, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩
private theorem Yblk_perm_inj : ∀ r : Fin 15, ∀ i j : Fin 5, YblkPerm r i = YblkPerm r j → i = j := by decide +kernel
private theorem Yblk_perm_eq : ∀ r : Fin 15, ∀ i : Fin 5, yIdx r i = (if YblkWhich r then baseCol0 else baseCol1) (YblkPerm r i) := by decide +kernel
private lemma Yblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 15) :
    Yblk x y r ∈ Slice5 (uLo x y) (vLo y) := by
  have hbnd := bounds_Lo hx hy
  have hbase := A2_ABCE_valid (uLo_pos hx hy) (uLo_lt_one hx hy) (vLo_pos hy)
    (vLo_lt_uLo hx hy) hbnd.1 hbnd.2
  have hb : (fun i => pt x y ((if YblkWhich r then baseCol0 else baseCol1) i)) ∈ Slice5 (uLo x y) (vLo y) := by
    cases hw : YblkWhich r <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · convert hbase.2 using 1; ext i; fin_cases i <;> rfl
    · convert hbase.1 using 1; ext i; fin_cases i <;> rfl
  exact slice5_of_perm (pt x y) _ (yIdx r) hb (YblkPerm r) (Yblk_perm_inj r) (Yblk_perm_eq r)

def ZblkWhich (r : Fin 15) : Bool := match r.1 with
  | 0 => true
  | 1 => false
  | 2 => true
  | 3 => true
  | 4 => true
  | 5 => true
  | 6 => false
  | 7 => true
  | 8 => false
  | 9 => false
  | 10 => false
  | 11 => false
  | 12 => false
  | 13 => false
  | _ => false
def ZblkPerm (r : Fin 15) (i : Fin 5) : Fin 5 := match r.1, i.1 with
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
  | 7, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 7, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 7, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 7, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 7, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 8, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 8, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 8, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 8, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 8, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 9, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 9, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 9, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 9, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 9, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 10, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 10, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 10, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 10, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 10, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 11, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 11, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 11, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 11, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 11, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 12, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 12, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 12, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 12, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 12, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 13, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 13, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 13, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 13, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 13, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 14, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 14, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 14, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 14, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 14, 4 => ⟨4, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩
private theorem Zblk_perm_inj : ∀ r : Fin 15, ∀ i j : Fin 5, ZblkPerm r i = ZblkPerm r j → i = j := by decide +kernel
private theorem Zblk_perm_eq : ∀ r : Fin 15, ∀ i : Fin 5, zIdx r i = (if ZblkWhich r then baseCol0 else baseCol1) (ZblkPerm r i) := by decide +kernel
private lemma Zblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 15) :
    Zblk x y r ∈ Slice5 (uLo x y) (vLo y) := by
  have hbnd := bounds_Lo hx hy
  have hbase := A2_ABCE_valid (uLo_pos hx hy) (uLo_lt_one hx hy) (vLo_pos hy)
    (vLo_lt_uLo hx hy) hbnd.1 hbnd.2
  have hb : (fun i => pt x y ((if ZblkWhich r then baseCol0 else baseCol1) i)) ∈ Slice5 (uLo x y) (vLo y) := by
    cases hw : ZblkWhich r <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · convert hbase.2 using 1; ext i; fin_cases i <;> rfl
    · convert hbase.1 using 1; ext i; fin_cases i <;> rfl
  exact slice5_of_perm (pt x y) _ (zIdx r) hb (ZblkPerm r) (Zblk_perm_inj r) (Zblk_perm_eq r)

private lemma det_tri_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : Fin 51) :
    det (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 ≠ 0 := by
  rw [det_tri hx hy t]
  have hg := (gScaleLo_pos hx hy).ne'
  have hs : (sgn t : ℝ) ≠ 0 := by rcases sgn_pm t with h | h <;> simp [h]
  exact mul_ne_zero hg (mul_ne_zero hs (D_ne hx hy t))

private theorem slot_perm_ok : ∀ (r : Fin 15) (i j : Fin 5), (match slot r i j with | none => true | some t => isPerm3 (triIdx t) (xIdx r i, yIdx r i, zIdx r j)) = true := by decide +kernel

private lemma det_slot_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 15) (i j : Fin 5) (t : Fin 51)
    (hs : slot r i j = some t) : det (Xblk x y r i) (Yblk x y r i) (Zblk x y r j) ≠ 0 := by
  have hp := slot_perm_ok r i j; rw [hs] at hp
  exact det_ne_of_isPerm3 (pt x y) hp (det_tri_ne hx hy t)

private lemma circ_slot_eq {x y : ℝ} (r : Fin 15) (i j : Fin 5) (t : Fin 51)
    (hs : slot r i j = some t) (F : E → E → ℝ) (hF : PathLaw F) :
    circulation F (Xblk x y r i) (Yblk x y r i) (Zblk x y r j) /
      det (Xblk x y r i) (Yblk x y r i) (Zblk x y r j) =
    circulation F (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 /
      det (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 := by
  have hp := slot_perm_ok r i j; rw [hs] at hp
  exact circ_div_det_of_isPerm3 (pt x y) hp F hF

def edgeArr (e : Fin 26) : Fin 8 × Fin 8 := match e.1 with
  | 0 => (⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩)
  | 1 => (⟨0, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩)
  | 2 => (⟨0, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 3 => (⟨0, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 4 => (⟨0, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 5 => (⟨1, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩)
  | 6 => (⟨1, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩)
  | 7 => (⟨1, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩)
  | 8 => (⟨1, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 9 => (⟨1, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 10 => (⟨1, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 11 => (⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩)
  | 12 => (⟨2, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩)
  | 13 => (⟨2, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 14 => (⟨2, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 15 => (⟨2, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 16 => (⟨3, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩)
  | 17 => (⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 18 => (⟨3, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 19 => (⟨3, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 20 => (⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 21 => (⟨4, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 22 => (⟨4, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 23 => (⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 24 => (⟨5, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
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
  | 1, 4 => true
  | 4, 1 => true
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

def directEdge (u v : Fin 8) : Option (Fin 26) := match u.1, v.1 with
  | 0, 2 => some ⟨0, of_decide_eq_true rfl⟩
  | 0, 3 => some ⟨1, of_decide_eq_true rfl⟩
  | 0, 5 => some ⟨2, of_decide_eq_true rfl⟩
  | 0, 6 => some ⟨3, of_decide_eq_true rfl⟩
  | 0, 7 => some ⟨4, of_decide_eq_true rfl⟩
  | 1, 2 => some ⟨5, of_decide_eq_true rfl⟩
  | 1, 3 => some ⟨6, of_decide_eq_true rfl⟩
  | 1, 4 => some ⟨7, of_decide_eq_true rfl⟩
  | 1, 5 => some ⟨8, of_decide_eq_true rfl⟩
  | 1, 6 => some ⟨9, of_decide_eq_true rfl⟩
  | 1, 7 => some ⟨10, of_decide_eq_true rfl⟩
  | 2, 3 => some ⟨11, of_decide_eq_true rfl⟩
  | 2, 4 => some ⟨12, of_decide_eq_true rfl⟩
  | 2, 5 => some ⟨13, of_decide_eq_true rfl⟩
  | 2, 6 => some ⟨14, of_decide_eq_true rfl⟩
  | 2, 7 => some ⟨15, of_decide_eq_true rfl⟩
  | 3, 4 => some ⟨16, of_decide_eq_true rfl⟩
  | 3, 5 => some ⟨17, of_decide_eq_true rfl⟩
  | 3, 6 => some ⟨18, of_decide_eq_true rfl⟩
  | 3, 7 => some ⟨19, of_decide_eq_true rfl⟩
  | 4, 5 => some ⟨20, of_decide_eq_true rfl⟩
  | 4, 6 => some ⟨21, of_decide_eq_true rfl⟩
  | 4, 7 => some ⟨22, of_decide_eq_true rfl⟩
  | 5, 6 => some ⟨23, of_decide_eq_true rfl⟩
  | 5, 7 => some ⟨24, of_decide_eq_true rfl⟩
  | 6, 7 => some ⟨25, of_decide_eq_true rfl⟩
  | _, _ => none

def segInc (u v : Fin 8) (e : Fin 26) : ℤ :=
  match directEdge u v with
  | some e0 => if e = e0 then 1 else 0
  | none => match directEdge v u with
    | some e0 => if e = e0 then -1 else 0
    | none => match u.1, v.1 with
      | 0, 1 => (if e.1 = 2 then 1 else 0) + (if e.1 = 8 then -1 else 0)
      | 1, 0 => (if e.1 = 2 then -1 else 0) + (if e.1 = 8 then 1 else 0)
      | 0, 4 => (if e.1 = 3 then 1 else 0) + (if e.1 = 21 then -1 else 0)
      | 4, 0 => (if e.1 = 3 then -1 else 0) + (if e.1 = 21 then 1 else 0)
      | _, _ => 0

def edgeTerms (e : Fin 26) : List (Fin 51 × ℤ) := match e.1 with
  | 0 => [(⟨0, of_decide_eq_true rfl⟩, -1), (⟨5, of_decide_eq_true rfl⟩, 1), (⟨6, of_decide_eq_true rfl⟩, 1), (⟨7, of_decide_eq_true rfl⟩, -1), (⟨8, of_decide_eq_true rfl⟩, 1), (⟨9, of_decide_eq_true rfl⟩, 1)]
  | 1 => [(⟨1, of_decide_eq_true rfl⟩, -1), (⟨5, of_decide_eq_true rfl⟩, -1), (⟨10, of_decide_eq_true rfl⟩, 1), (⟨11, of_decide_eq_true rfl⟩, -1), (⟨12, of_decide_eq_true rfl⟩, 1)]
  | 2 => [(⟨0, of_decide_eq_true rfl⟩, 1), (⟨1, of_decide_eq_true rfl⟩, 1), (⟨2, of_decide_eq_true rfl⟩, 1), (⟨3, of_decide_eq_true rfl⟩, 1), (⟨4, of_decide_eq_true rfl⟩, 1), (⟨7, of_decide_eq_true rfl⟩, 1), (⟨11, of_decide_eq_true rfl⟩, 1), (⟨13, of_decide_eq_true rfl⟩, 1), (⟨15, of_decide_eq_true rfl⟩, 1), (⟨16, of_decide_eq_true rfl⟩, 1)]
  | 3 => [(⟨2, of_decide_eq_true rfl⟩, -1), (⟨3, of_decide_eq_true rfl⟩, -1), (⟨6, of_decide_eq_true rfl⟩, -1), (⟨8, of_decide_eq_true rfl⟩, -1), (⟨10, of_decide_eq_true rfl⟩, -1), (⟨12, of_decide_eq_true rfl⟩, -1), (⟨13, of_decide_eq_true rfl⟩, -1), (⟨14, of_decide_eq_true rfl⟩, -1), (⟨15, of_decide_eq_true rfl⟩, -1), (⟨17, of_decide_eq_true rfl⟩, -1)]
  | 4 => [(⟨4, of_decide_eq_true rfl⟩, -1), (⟨9, of_decide_eq_true rfl⟩, -1), (⟨14, of_decide_eq_true rfl⟩, 1), (⟨16, of_decide_eq_true rfl⟩, -1), (⟨17, of_decide_eq_true rfl⟩, 1)]
  | 5 => [(⟨0, of_decide_eq_true rfl⟩, 1), (⟨18, of_decide_eq_true rfl⟩, 1), (⟨19, of_decide_eq_true rfl⟩, 1), (⟨20, of_decide_eq_true rfl⟩, 1), (⟨21, of_decide_eq_true rfl⟩, 1), (⟨22, of_decide_eq_true rfl⟩, 1)]
  | 6 => [(⟨1, of_decide_eq_true rfl⟩, 1), (⟨18, of_decide_eq_true rfl⟩, -1), (⟨23, of_decide_eq_true rfl⟩, 1), (⟨24, of_decide_eq_true rfl⟩, 1), (⟨25, of_decide_eq_true rfl⟩, 1), (⟨26, of_decide_eq_true rfl⟩, 1)]
  | 7 => [(⟨2, of_decide_eq_true rfl⟩, 1), (⟨19, of_decide_eq_true rfl⟩, -1), (⟨23, of_decide_eq_true rfl⟩, -1), (⟨27, of_decide_eq_true rfl⟩, 1), (⟨28, of_decide_eq_true rfl⟩, 1)]
  | 8 => [(⟨0, of_decide_eq_true rfl⟩, -1), (⟨1, of_decide_eq_true rfl⟩, -1), (⟨2, of_decide_eq_true rfl⟩, -1), (⟨3, of_decide_eq_true rfl⟩, -1), (⟨4, of_decide_eq_true rfl⟩, -1), (⟨20, of_decide_eq_true rfl⟩, -1), (⟨24, of_decide_eq_true rfl⟩, -1), (⟨27, of_decide_eq_true rfl⟩, -1), (⟨29, of_decide_eq_true rfl⟩, -1), (⟨30, of_decide_eq_true rfl⟩, -1)]
  | 9 => [(⟨3, of_decide_eq_true rfl⟩, 1), (⟨21, of_decide_eq_true rfl⟩, -1), (⟨25, of_decide_eq_true rfl⟩, -1), (⟨28, of_decide_eq_true rfl⟩, -1), (⟨29, of_decide_eq_true rfl⟩, 1), (⟨31, of_decide_eq_true rfl⟩, -1)]
  | 10 => [(⟨4, of_decide_eq_true rfl⟩, 1), (⟨22, of_decide_eq_true rfl⟩, -1), (⟨26, of_decide_eq_true rfl⟩, -1), (⟨30, of_decide_eq_true rfl⟩, 1), (⟨31, of_decide_eq_true rfl⟩, 1)]
  | 11 => [(⟨5, of_decide_eq_true rfl⟩, 1), (⟨18, of_decide_eq_true rfl⟩, 1), (⟨32, of_decide_eq_true rfl⟩, 1), (⟨33, of_decide_eq_true rfl⟩, 1), (⟨34, of_decide_eq_true rfl⟩, 1), (⟨35, of_decide_eq_true rfl⟩, 1)]
  | 12 => [(⟨6, of_decide_eq_true rfl⟩, 1), (⟨19, of_decide_eq_true rfl⟩, 1), (⟨32, of_decide_eq_true rfl⟩, -1), (⟨36, of_decide_eq_true rfl⟩, 1), (⟨37, of_decide_eq_true rfl⟩, 1), (⟨38, of_decide_eq_true rfl⟩, 1)]
  | 13 => [(⟨7, of_decide_eq_true rfl⟩, -1), (⟨20, of_decide_eq_true rfl⟩, 1), (⟨33, of_decide_eq_true rfl⟩, -1), (⟨36, of_decide_eq_true rfl⟩, -1), (⟨39, of_decide_eq_true rfl⟩, -1), (⟨40, of_decide_eq_true rfl⟩, -1)]
  | 14 => [(⟨8, of_decide_eq_true rfl⟩, 1), (⟨21, of_decide_eq_true rfl⟩, 1), (⟨34, of_decide_eq_true rfl⟩, -1), (⟨37, of_decide_eq_true rfl⟩, -1), (⟨39, of_decide_eq_true rfl⟩, 1), (⟨41, of_decide_eq_true rfl⟩, -1)]
  | 15 => [(⟨9, of_decide_eq_true rfl⟩, 1), (⟨22, of_decide_eq_true rfl⟩, 1), (⟨35, of_decide_eq_true rfl⟩, -1), (⟨38, of_decide_eq_true rfl⟩, -1), (⟨40, of_decide_eq_true rfl⟩, 1), (⟨41, of_decide_eq_true rfl⟩, 1)]
  | 16 => [(⟨10, of_decide_eq_true rfl⟩, 1), (⟨23, of_decide_eq_true rfl⟩, 1), (⟨32, of_decide_eq_true rfl⟩, 1), (⟨42, of_decide_eq_true rfl⟩, 1), (⟨43, of_decide_eq_true rfl⟩, 1), (⟨44, of_decide_eq_true rfl⟩, 1)]
  | 17 => [(⟨11, of_decide_eq_true rfl⟩, -1), (⟨24, of_decide_eq_true rfl⟩, 1), (⟨33, of_decide_eq_true rfl⟩, 1), (⟨42, of_decide_eq_true rfl⟩, -1), (⟨45, of_decide_eq_true rfl⟩, -1)]
  | 18 => [(⟨12, of_decide_eq_true rfl⟩, 1), (⟨25, of_decide_eq_true rfl⟩, 1), (⟨34, of_decide_eq_true rfl⟩, 1), (⟨43, of_decide_eq_true rfl⟩, -1), (⟨46, of_decide_eq_true rfl⟩, 1)]
  | 19 => [(⟨26, of_decide_eq_true rfl⟩, 1), (⟨35, of_decide_eq_true rfl⟩, 1), (⟨44, of_decide_eq_true rfl⟩, -1), (⟨45, of_decide_eq_true rfl⟩, 1), (⟨46, of_decide_eq_true rfl⟩, -1)]
  | 20 => [(⟨13, of_decide_eq_true rfl⟩, -1), (⟨27, of_decide_eq_true rfl⟩, 1), (⟨36, of_decide_eq_true rfl⟩, 1), (⟨42, of_decide_eq_true rfl⟩, 1), (⟨47, of_decide_eq_true rfl⟩, -1), (⟨48, of_decide_eq_true rfl⟩, -1)]
  | 21 => [(⟨2, of_decide_eq_true rfl⟩, 1), (⟨6, of_decide_eq_true rfl⟩, 1), (⟨10, of_decide_eq_true rfl⟩, 1), (⟨13, of_decide_eq_true rfl⟩, 1), (⟨14, of_decide_eq_true rfl⟩, 1), (⟨28, of_decide_eq_true rfl⟩, 1), (⟨37, of_decide_eq_true rfl⟩, 1), (⟨43, of_decide_eq_true rfl⟩, 1), (⟨47, of_decide_eq_true rfl⟩, 1), (⟨49, of_decide_eq_true rfl⟩, 1)]
  | 22 => [(⟨14, of_decide_eq_true rfl⟩, -1), (⟨38, of_decide_eq_true rfl⟩, 1), (⟨44, of_decide_eq_true rfl⟩, 1), (⟨48, of_decide_eq_true rfl⟩, 1), (⟨49, of_decide_eq_true rfl⟩, -1)]
  | 23 => [(⟨15, of_decide_eq_true rfl⟩, 1), (⟨29, of_decide_eq_true rfl⟩, -1), (⟨39, of_decide_eq_true rfl⟩, -1), (⟨47, of_decide_eq_true rfl⟩, -1), (⟨50, of_decide_eq_true rfl⟩, -1)]
  | 24 => [(⟨16, of_decide_eq_true rfl⟩, 1), (⟨30, of_decide_eq_true rfl⟩, -1), (⟨40, of_decide_eq_true rfl⟩, -1), (⟨45, of_decide_eq_true rfl⟩, -1), (⟨48, of_decide_eq_true rfl⟩, -1), (⟨50, of_decide_eq_true rfl⟩, 1)]
  | _ => [(⟨17, of_decide_eq_true rfl⟩, -1), (⟨31, of_decide_eq_true rfl⟩, -1), (⟨41, of_decide_eq_true rfl⟩, -1), (⟨46, of_decide_eq_true rfl⟩, 1), (⟨49, of_decide_eq_true rfl⟩, 1), (⟨50, of_decide_eq_true rfl⟩, -1)]

def bDir (e : Fin 26) : ℤ := match e.1 with
  | 2 => 5
  | 3 => -5
  | 5 => 5
  | 8 => -5
  | 11 => 5
  | 16 => 5
  | 21 => 5
  | _ => 0

def bdryList : List (Fin 26 × ℤ) := [(⟨2, of_decide_eq_true rfl⟩, 5), (⟨3, of_decide_eq_true rfl⟩, -5), (⟨5, of_decide_eq_true rfl⟩, 5), (⟨8, of_decide_eq_true rfl⟩, -5), (⟨11, of_decide_eq_true rfl⟩, 5), (⟨16, of_decide_eq_true rfl⟩, 5), (⟨21, of_decide_eq_true rfl⟩, 5)]

private theorem used_sym : ∀ u v : Fin 8, usedPair v u = usedPair u v := by decide +kernel
private theorem used_tri : ∀ t : Fin 51, usedPair (triIdx t).1 (triIdx t).2.1 = true ∧ usedPair (triIdx t).2.1 (triIdx t).2.2 = true ∧ usedPair (triIdx t).2.2 (triIdx t).1 = true := by decide +kernel
private theorem seg_diag : ∀ (u : Fin 8) (e : Fin 26), segInc u u e = 0 := by decide +kernel
private theorem seg_skew : ∀ (u v : Fin 8) (e : Fin 26), segInc v u e = -segInc u v e := by decide +kernel
private theorem direct_ok : ∀ (u v : Fin 8), (match directEdge u v with | none => true | some e0 => decide (edgeArr e0 = (u, v))) = true := by decide +kernel
private theorem tri_inc_ok : ∀ (t : Fin 51) (e : Fin 26), listWeight (edgeTerms e) t = sgn t * (segInc (triIdx t).1 (triIdx t).2.1 e + segInc (triIdx t).2.1 (triIdx t).2.2 e + segInc (triIdx t).2.2 (triIdx t).1 e) := by decide +kernel
private theorem bdry_list_ok : ∀ e : Fin 26, bDir e = listWeight bdryList e := by decide +kernel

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
private lemma edge_val_25 (x y : ℝ) :
    ((edgeTerms ⟨25, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨25, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_25 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]

set_option linter.unusedSimpArgs false in
private lemma edge_balance {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (F : E → E → ℝ) (hF : PathLaw F) :
    ∑ t : Fin 51, (sgn t : ℝ) * val x y (CPoly t) *
        circulation F (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 =
      (5 : ℝ) * val x y WPoly * boundary F O (B 1) (C 1 (uLo x y)) (D 1 (vLo y)) (E₀ 1) := by
  have hskew : ∀ a b, F b a = -F a b := fun a b => by linarith only [hF.1 a b]
  have hval_nil : val x y [] = 0 := rfl
  have hsx := bounds_Lo hx hy
  have hv1 : vLo y < 1 := (vLo_lt_6d25 hy).trans (by norm_num)
  have hsy_gt := sy_gt_one_add_u (uLo_pos hx hy) (uLo_lt_one hx hy) (vLo_pos hy) hv1
  have hsy_lt := sy_lt_two_add_u (uLo_pos hx hy) (uLo_lt_one hx hy) (vLo_pos hy) (vLo_lt_uLo hx hy)
  have h5_seg : pt x y 5 ∈ segment ℝ (pt x y 0) (pt x y 1) := by
    refine ⟨1 - (sx (uLo x y) (vLo y) - 1 - vLo y), sx (uLo x y) (vLo y) - 1 - vLo y, by linarith, by linarith, by ring, ?_⟩
    ext j; fin_cases j <;> simp [pt, O, B, xy, PiLp.add_apply, PiLp.smul_apply]
  have h6_seg : pt x y 6 ∈ segment ℝ (pt x y 0) (pt x y 4) := by
    refine ⟨1 - (sy (uLo x y) (vLo y) - 1 - uLo x y), sy (uLo x y) (vLo y) - 1 - uLo x y, by linarith, by linarith, by ring, ?_⟩
    ext j; fin_cases j <;> simp [pt, O, E₀, xy, PiLp.add_apply, PiLp.smul_apply]
  have hsub01 := hF.2 (pt x y 0) (pt x y 1) (pt x y 5) h5_seg
  have hsub04 := hF.2 (pt x y 0) (pt x y 4) (pt x y 6) h6_seg
  let edgeF : Fin 26 → ℝ := fun e => F (pt x y (edgeArr e).1) (pt x y (edgeArr e).2)
  have hseg : ∀ u v : Fin 8, usedPair u v = true → F (pt x y u) (pt x y v) = ∑ e : Fin 26, (segInc u v e : ℝ) * edgeF e := by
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
      · rw [sum_eq_list_sum edgeF (segInc ⟨0, of_decide_eq_true rfl⟩ ⟨1, of_decide_eq_true rfl⟩) [(⟨2, of_decide_eq_true rfl⟩, 1), (⟨8, of_decide_eq_true rfl⟩, -1)] (by decide +kernel)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeF, edgeArr, add_zero, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
        have s1 := hskew (pt x y 1) (pt x y 5); dsimp only [pt] at *; linarith only [hsub01, s1]
      · rw [sum_eq_list_sum edgeF (segInc ⟨0, of_decide_eq_true rfl⟩ ⟨4, of_decide_eq_true rfl⟩) [(⟨3, of_decide_eq_true rfl⟩, 1), (⟨21, of_decide_eq_true rfl⟩, -1)] (by decide +kernel)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeF, edgeArr, add_zero, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
        have s1 := hskew (pt x y 4) (pt x y 6); dsimp only [pt] at *; linarith only [hsub04, s1]
  have hedge : ∀ e : Fin 26, ((edgeTerms e).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir e : ℝ) * val x y WPoly := by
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
    · exact edge_val_25 x y
  have hbdry : ∑ e : Fin 26, (bDir e : ℝ) * edgeF e = (5 : ℝ) * boundary F (pt x y 0) (pt x y 1) (pt x y 2) (pt x y 3) (pt x y 4) := by
    rw [sum_eq_list_sum edgeF bDir bdryList bdry_list_ok]
    simp only [bdryList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeF, edgeArr, boundary, add_zero, Int.cast_ofNat, Int.cast_neg]
    have s40 := hskew (pt x y 0) (pt x y 4); have s15 := hskew (pt x y 1) (pt x y 5); have s46 := hskew (pt x y 4) (pt x y 6)
    dsimp only [pt] at hsub01 hsub04 s40 s15 s46 ⊢; linarith only [hsub01, hsub04, s40, s15, s46]
  change ∑ t : Fin 51, (sgn t : ℝ) * val x y (CPoly t) *
      circulation F (pt x y (triIdx t).1) (pt x y (triIdx t).2.1) (pt x y (triIdx t).2.2) =
    (5 : ℝ) * val x y WPoly * boundary F (pt x y 0) (pt x y 1) (pt x y 2) (pt x y 3) (pt x y 4)
  exact edge_balance_fast (pt x y) triIdx sgn CPoly WPoly edgeF _ segInc usedPair edgeTerms bDir F used_tri hseg tri_inc_ok hedge hbdry

theorem a2lo_open {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Published (Skew.beveled 1 (uLo x y) (vLo y)) 5 := by
  have hsz := bevel_size (uLo_pos hx hy) (uLo_lt_one hx hy) (vLo_pos hy) ((vLo_lt_6d25 hy).trans (by norm_num))
  exact published_of_shared hsz.pent hsz.order.cycle hx.le hy.le (gScaleLo_pos hx hy)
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
  · rcases mul_eq_zero.mp h1 with h3 | h4
    · linarith
    · linarith
  · linarith

theorem five_a2lo_open {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv_hi : v < 6 / 25)
    (hlo : 2 < sx u v) (hhi : sx u v < 2 + v) : Published (Skew.beveled 1 u v) 5 := by
  let y : ℝ := 25 * v / (6 - 25 * v)
  have hy : 0 < y := div_pos (by positivity) (by linarith)
  have hv_eq : vLo y = v := by
    have h1 : 6 - 25 * v ≠ 0 := by linarith
    have h1y : 25 * (1 + y) ≠ 0 := by positivity
    have hy_mul : y * (6 - 25 * v) = 25 * v := by dsimp [y]; field_simp [h1]
    unfold vLo; rw [div_eq_iff h1y]
    linear_combination hy_mul
  let x : ℝ := (sx u v - 2) / (2 + v - sx u v)
  have hx : 0 < x := div_pos (by linarith) (by linarith)
  have hsx_eq : sx (uLo x y) v = sx u v := by
    rw [← hv_eq, sxLo_eq_div hx hy]
    have hr := (rLo_pos hx hy).ne'
    have hid : sxRLo x y / rLo x y = 2 + vLo y * x / (1 + x) := by
      rw [vLo_eq_div hx hy]; have h1 : 1 + x ≠ 0 := by linarith
      have hok := Bi.verified _ _ sxLo_hid_ok x y; have ha : val x y [[1], [1]] = 1 + x := by simp [val, atR]
      have hb : val x y [[0], [1]] = x := by simp [val, atR]
      simp only [times_apply, plus_apply, val_scalePoly, ha, hb, Int.cast_ofNat] at hok; change sxRLo x y * (1 + x) = 2 * rLo x y + x * (2 * rLo x y + vRLo x y) at hok; field_simp [hr, h1]; linear_combination hok
    have hb : 2 + v - sx u v ≠ 0 := by linarith
    have hx_mul : x * (2 + v - sx u v) = sx u v - 2 := by dsimp [x]; field_simp [hb]
    have h1x : 1 + x ≠ 0 := by linarith
    rw [hid, hv_eq]
    have hstep : v * x = (sx u v - 2) * (1 + x) := by
      calc v * x = (sx u v - 2) + (v * x - (sx u v - 2)) := by ring
        _ = (sx u v - 2) + (v * x - x * (2 + v - sx u v)) := by rw [← hx_mul]
        _ = (sx u v - 2) * (1 + x) := by ring
    rw [hstep, mul_div_cancel_right₀ _ h1x]; ring
  have hu_eq : uLo x y = u := sx_inj_u (uLo_pos hx hy) (uLo_lt_one hx hy) hu hu1 hv (hv_hi.trans (by norm_num)) hsx_eq
  simpa [hu_eq, hv_eq] using a2lo_open hx hy

theorem five_a2lo {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv_hi : v ≤ 6 / 25)
    (hlo : 2 ≤ sx u v) (hhi : sx u v ≤ 2 + v) : Published (Skew.beveled 1 u v) 5 := by
  -- Approach the boundary in the coordinates (sx, v), then invert.
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 6 / 25 ∧ 2 < sx p.1 p.2 ∧ sx p.1 p.2 < 2 + p.2}
  refine bevel_closure (S := S) (fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1.trans (by norm_num),
    five_a2lo_open hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2⟩) hu hu1 hv (hv_hi.trans_lt (by norm_num)) ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hv1 : v < 1 := hv_hi.trans_lt (by norm_num)
  have hu_cont : ContinuousAt (fun p : ℝ × ℝ => ((3 * p.1 - 5) * (1 + p.2) - 5 * p.2 ^ 2) / ((1 - p.2) * (5 * (1 + p.2) - (3 * p.1 - 5)))) (sx u v, v) := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    have h1 : 1 - v ≠ 0 := by linarith
    have h2 : 5 * (1 + v) - (3 * sx u v - 5) ≠ 0 := by linarith
    exact mul_ne_zero h1 h2
  have hu_at : ((3 * sx u v - 5) * (1 + v) - 5 * v ^ 2) / ((1 - v) * (5 * (1 + v) - (3 * sx u v - 5))) = u := by
    have hD := (denUV_pos hu hu1 hv hv1).ne'
    have h1 : 1 - v ≠ 0 := by linarith
    have h2 : 5 * (1 + v) - (3 * sx u v - 5) ≠ 0 := by linarith
    rw [div_eq_iff (mul_ne_zero h1 h2)]
    unfold sx fx; field_simp [hD]; unfold denUV; ring
  rw [Metric.continuousAt_iff] at hu_cont
  obtain ⟨δ0, hδ0, hball⟩ := hu_cont (min ε (min u (1 - u)) / 2) (by positivity)
  let δv : ℝ := min (min (δ0 / 4) (ε / 2)) (v / 4)
  have hδv : 0 < δv := lt_min (lt_min (by positivity) (by positivity)) (by linarith)
  let v' : ℝ := v - δv
  have hv'0 : 0 < v' := by dsimp [v']; linarith [min_le_right (min (δ0 / 4) (ε / 2)) (v / 4)]
  have hv'hi : v' < 6 / 25 := by dsimp [v']; linarith
  -- Pick s' in (2, 2 + v') within δ0/2 of sx u v!
  let s' : ℝ := min (max (sx u v) (2 + δv / 2)) (2 + v' - δv / 2)
  have hs'lo : 2 < s' := by
    dsimp [s', v']; apply lt_min (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    linarith [min_le_right (min (δ0 / 4) (ε / 2)) (v / 4)]
  have hs'hi : s' < 2 + v' := by dsimp [s']; exact (min_le_right _ _).trans_lt (by linarith)
  have hdist_s : |s' - sx u v| < δ0 := by
    have hδv_d : δv ≤ δ0 / 4 := (min_le_left _ _).trans (min_le_left _ _)
    rw [abs_lt]; constructor
    · have h1 : sx u v - δ0 < s' := by
        dsimp [s', v']; exact lt_min (lt_of_lt_of_le (by linarith) (le_max_left _ _)) (by linarith)
      linarith
    · have h2 : s' < sx u v + δ0 := by
        dsimp [s', v']; exact (min_le_left _ _).trans_lt (max_lt (by linarith) (by linarith))
      linarith
  have hdist_v : |v' - v| < δ0 := by
    have hδv_d : δv ≤ δ0 / 4 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp [v']; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδv]; linarith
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
    have hv'1 : v' < 1 := hv'hi.trans (by norm_num)
    have hD' := (denUV_pos hu'0 hu'1 hv'0 hv'1).ne'
    have h1 : 1 - v' ≠ 0 := by linarith
    have h2 : 5 * (1 + v') - (3 * s' - 5) ≠ 0 := by linarith
    have hmul : denUV u' v' * (3 * (sx u' v' - s')) = 0 := by
      rw [sx, fx]; field_simp [hD']; dsimp [u']; unfold denUV; field_simp [h1, h2]; ring
    have h0 := (mul_eq_zero.mp hmul).resolve_left hD'
    linarith
  refine ⟨(u', v'), ⟨hu'0, hu'1, hv'0, hv'hi, by rwa [hsx'], by rwa [hsx']⟩, ?_⟩
  rw [dist_comm, Prod.dist_eq, max_lt_iff]; dsimp only
  constructor
  · rw [Real.dist_eq]; linarith [min_le_left ε (min u (1 - u))]
  · rw [Real.dist_eq]; dsimp [v']; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδv]
    have hm : δv ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith

end PentMix.Table.Param.SkewFiveA2Lo
