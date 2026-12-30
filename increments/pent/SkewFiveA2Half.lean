import SkewFiveA2HalfData
import SkewFiveFast

/-! End-to-end proof of 5-copy complete mixability for Region A2Half (`1/2 ≤ v < 1, 2 + v/2 ≤ sx u v ≤ 5/2`, covering all `1/2 ≤ v ≤ u < 1`). -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.SkewFiveA2Half
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open PentMix.Table.Param.SkewOut PentMix.Table.Param.SkewFive
open PentMix.Table.Param.SkewFiveFast
open PentMix.Table.Param.Bi PentMix.Table.Param.Birkhoff Normalize

def rP : Poly := [[184, 700, 876, 360], [344, 1340, 1716, 720], [160, 640, 840, 360]]
def uRP : Poly := [[88, 364, 492, 216], [248, 1004, 1332, 576], [160, 640, 840, 360]]
def vRP : Poly := [[92, 442, 696, 360], [172, 842, 1356, 720], [80, 400, 660, 360]]
def sxRP : Poly := [[414, 1621, 2100, 900], [820, 3230, 4200, 1800], [400, 1600, 2100, 900]]
def syRP : Poly := [[415, 1639, 2124, 900], [800, 3200, 4200, 1800], [400, 1600, 2100, 900]]
def gNumP : Poly := [[1]]
def gDenP : Poly := [[1472, 7808, 15408, 13392, 4320], [4224, 22656, 45216, 39744, 12960], [4032, 21888, 44208, 39312, 12960], [1280, 7040, 14400, 12960, 4320]]

def rHi (x y : ℝ) : ℝ := val x y rP
def uRHi (x y : ℝ) : ℝ := val x y uRP
def vRHi (x y : ℝ) : ℝ := val x y vRP
def sxRHi (x y : ℝ) : ℝ := val x y sxRP
def syRHi (x y : ℝ) : ℝ := val x y syRP
def gNumHi : ℝ := 1
def gDenHi (x y : ℝ) : ℝ := val x y gDenP
def gScaleHi (x y : ℝ) : ℝ := gNumHi / gDenHi x y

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
lemma rHi_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < rHi x y := val_pos_of_anyPos hx hy rP rP_nn rP_pos_b
lemma gDenHi_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < gDenHi x y := val_pos_of_anyPos hx hy gDenP gDenP_nn gDenP_pos_b
lemma gScaleHi_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < gScaleHi x y := div_pos one_pos (gDenHi_pos hx hy)

def uHi (x y : ℝ) : ℝ := uRHi x y / rHi x y
def vHi (y : ℝ) : ℝ := (1 + 2 * y) / (2 * (1 + y))
lemma uHi_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < uHi x y := div_pos (val_pos_of_anyPos hx hy uRP uRP_nn uRP_pos_b) (rHi_pos hx hy)
lemma uHi_lt_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : uHi x y < 1 := by
  unfold uHi; rw [div_lt_one (rHi_pos hx hy)]
  have h := val_pos_of_anyPos hx hy (subP rP uRP) r_sub_uR_nn r_sub_uR_pos_b
  rw [val_subP] at h; change 0 < rHi x y - uRHi x y at h; linarith
lemma vHi_pos {y : ℝ} (hy : 0 < y) : 0 < vHi y := by unfold vHi; positivity
lemma vHi_lt_one {y : ℝ} (hy : 0 < y) : vHi y < 1 := by unfold vHi; rw [div_lt_one (by positivity)]; linarith
private theorem vHi_div_ok : Bi.eq (times [[1, 2]] rP) (times [[2, 2]] vRP) = true := by decide +kernel
private lemma vHi_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : vHi y = vRHi x y / rHi x y := by
  have h := Bi.verified _ _ vHi_div_ok x y
  have h1 : val x y [[1, 2]] = 1 + 2 * y := by simp [val, atR]; ring
  have h2 : val x y [[2, 2]] = 2 * (1 + y) := by simp [val, atR]; ring
  rw [times_apply, times_apply, h1, h2] at h
  have hr : val x y rP ≠ 0 := (rHi_pos hx hy).ne'; have hd : 2 * (1 + y) ≠ 0 := by positivity
  unfold vHi vRHi rHi; rw [div_eq_div_iff hd hr]; linear_combination h
private theorem sxHi_ok : Bi.eq (scalePoly 3 (times sxRP (denPoly rP uRP vRP))) (scalePoly 5 (plus (times rP (denPoly rP uRP vRP)) (plus (times uRP (times rP rP)) (times (times vRP vRP) (subP rP uRP))))) = true := by decide +kernel
private theorem syHi_ok : Bi.eq (scalePoly 3 (times syRP (denPoly rP uRP vRP))) (scalePoly 5 (plus (times rP (denPoly rP uRP vRP)) (plus (times vRP (times rP rP)) (times (times uRP uRP) (subP rP vRP))))) = true := by decide +kernel
private lemma sxHi_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : sx (uHi x y) (vHi y) = sxRHi x y / rHi x y := by
  rw [vHi_eq_div hx hy]; unfold uHi
  exact sx_eq_div_of_poly rP uRP vRP sxRP (rHi_pos hx hy) (uHi_pos hx hy) (uHi_lt_one hx hy) (by change 0 < vRHi x y / rHi x y; rw [← vHi_eq_div hx hy]; exact vHi_pos hy) (by change vRHi x y / rHi x y < 1; rw [← vHi_eq_div hx hy]; exact vHi_lt_one hy) sxHi_ok
private lemma syHi_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : sy (uHi x y) (vHi y) = syRHi x y / rHi x y := by
  rw [vHi_eq_div hx hy]; unfold uHi
  exact sy_eq_div_of_poly rP uRP vRP syRP (rHi_pos hx hy) (uHi_pos hx hy) (uHi_lt_one hx hy) (by change 0 < vRHi x y / rHi x y; rw [← vHi_eq_div hx hy]; exact vHi_pos hy) (by change vRHi x y / rHi x y < 1; rw [← vHi_eq_div hx hy]; exact vHi_lt_one hy) syHi_ok
private theorem sxHi_hid_ok : Bi.eq (times (scalePoly 2 sxRP) [[1], [1]]) (plus (plus (scalePoly 4 rP) vRP) (times [[0], [5]] rP)) = true := by decide +kernel
private theorem b1_Hi_nn : nn (subP sxRP (scalePoly 2 rP)) = true := by decide +kernel
private theorem b2_Hi_nn : nn (subP (plus (scalePoly 2 rP) vRP) sxRP) = true := by decide +kernel
private theorem b3_Hi_nn : nn (subP (plus (scalePoly 2 rP) uRP) syRP) = true := by decide +kernel
lemma bounds_Hi {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 ≤ sx (uHi x y) (vHi y) ∧ sx (uHi x y) (vHi y) ≤ 2 + vHi y ∧ sy (uHi x y) (vHi y) ≤ 2 + uHi x y := by
  rw [sxHi_eq_div hx hy, syHi_eq_div hx hy, vHi_eq_div hx hy]; unfold uHi; have hr := rHi_pos hx hy; refine ⟨?_, ?_, ?_⟩
  · have h := Bi.nonneg _ b1_Hi_nn hx.le hy.le; simp only [val_subP, val_scalePoly, Int.cast_ofNat] at h
    change 0 ≤ sxRHi x y - 2 * rHi x y at h; rw [le_div_iff₀ hr]; linarith
  · have h := Bi.nonneg _ b2_Hi_nn hx.le hy.le; simp only [val_subP, plus_apply, val_scalePoly, Int.cast_ofNat] at h
    change 0 ≤ 2 * rHi x y + vRHi x y - sxRHi x y at h; rw [div_le_iff₀ hr]; nlinarith [div_mul_cancel₀ (vRHi x y) hr.ne']
  · have h := Bi.nonneg _ b3_Hi_nn hx.le hy.le; simp only [val_subP, plus_apply, val_scalePoly, Int.cast_ofNat] at h
    change 0 ≤ 2 * rHi x y + uRHi x y - syRHi x y at h; rw [div_le_iff₀ hr]; nlinarith [div_mul_cancel₀ (uRHi x y) hr.ne']

def pt (x y : ℝ) : Fin 8 → E
  | 0 => O
  | 1 => B 1
  | 2 => C 1 (uHi x y)
  | 3 => D 1 (vHi y)
  | 4 => E₀ 1
  | 5 => xy (sx (uHi x y) (vHi y) - 1 - vHi y) 0
  | 6 => xy 0 (sy (uHi x y) (vHi y) - 1 - uHi x y)
  | 7 => xy (sx (uHi x y) (vHi y) - 2) (sy (uHi x y) (vHi y) - 1 - uHi x y)

def triA (t : Fin 49) : Fin 8 := match t.1 with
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
  | 40 => ⟨3, of_decide_eq_true rfl⟩
  | 41 => ⟨3, of_decide_eq_true rfl⟩
  | 42 => ⟨3, of_decide_eq_true rfl⟩
  | 43 => ⟨3, of_decide_eq_true rfl⟩
  | 44 => ⟨3, of_decide_eq_true rfl⟩
  | 45 => ⟨4, of_decide_eq_true rfl⟩
  | 46 => ⟨4, of_decide_eq_true rfl⟩
  | 47 => ⟨4, of_decide_eq_true rfl⟩
  | _ => ⟨5, of_decide_eq_true rfl⟩
def triB (t : Fin 49) : Fin 8 := match t.1 with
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
  | 38 => ⟨5, of_decide_eq_true rfl⟩
  | 39 => ⟨5, of_decide_eq_true rfl⟩
  | 40 => ⟨4, of_decide_eq_true rfl⟩
  | 41 => ⟨4, of_decide_eq_true rfl⟩
  | 42 => ⟨4, of_decide_eq_true rfl⟩
  | 43 => ⟨5, of_decide_eq_true rfl⟩
  | 44 => ⟨6, of_decide_eq_true rfl⟩
  | 45 => ⟨5, of_decide_eq_true rfl⟩
  | 46 => ⟨5, of_decide_eq_true rfl⟩
  | 47 => ⟨6, of_decide_eq_true rfl⟩
  | _ => ⟨6, of_decide_eq_true rfl⟩
def triC (t : Fin 49) : Fin 8 := match t.1 with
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
  | 38 => ⟨6, of_decide_eq_true rfl⟩
  | 39 => ⟨7, of_decide_eq_true rfl⟩
  | 40 => ⟨5, of_decide_eq_true rfl⟩
  | 41 => ⟨6, of_decide_eq_true rfl⟩
  | 42 => ⟨7, of_decide_eq_true rfl⟩
  | 43 => ⟨7, of_decide_eq_true rfl⟩
  | 44 => ⟨7, of_decide_eq_true rfl⟩
  | 45 => ⟨6, of_decide_eq_true rfl⟩
  | 46 => ⟨7, of_decide_eq_true rfl⟩
  | 47 => ⟨7, of_decide_eq_true rfl⟩
  | _ => ⟨7, of_decide_eq_true rfl⟩
def triPts (x y : ℝ) (t : Fin 49) : E × E × E := (pt x y (triA t), pt x y (triB t), pt x y (triC t))


def pX (k : Fin 8) : Poly := match k.1 with
  | 0 => []
  | 1 => [[184, 700, 876, 360], [344, 1340, 1716, 720], [160, 640, 840, 360]]
  | 2 => [[184, 700, 876, 360], [344, 1340, 1716, 720], [160, 640, 840, 360]]
  | 3 => [[92, 442, 696, 360], [172, 842, 1356, 720], [80, 400, 660, 360]]
  | 4 => []
  | 5 => [[138, 479, 528, 180], [304, 1048, 1128, 360], [160, 560, 600, 180]]
  | 6 => []
  | _ => [[46, 221, 348, 180], [132, 550, 768, 360], [80, 320, 420, 180]]
def pY (k : Fin 8) : Poly := match k.1 with
  | 0 => []
  | 1 => []
  | 2 => [[88, 364, 492, 216], [248, 1004, 1332, 576], [160, 640, 840, 360]]
  | 3 => [[184, 700, 876, 360], [344, 1340, 1716, 720], [160, 640, 840, 360]]
  | 4 => [[184, 700, 876, 360], [344, 1340, 1716, 720], [160, 640, 840, 360]]
  | 5 => []
  | 6 => [[143, 575, 756, 324], [208, 856, 1152, 504], [80, 320, 420, 180]]
  | _ => [[143, 575, 756, 324], [208, 856, 1152, 504], [80, 320, 420, 180]]
def detP (a b c : Fin 8) : Poly :=
  subP (times (subP (pX b) (pX a)) (subP (pY c) (pY a)))
    (times (subP (pY b) (pY a)) (subP (pX c) (pX a)))
def qFacP : Poly := [[23, 53, 30], [20, 50, 30]]
theorem rSq_ok : Bi.eq (times gNumP (times rP rP)) (times qFacP gDenP) = true := by decide +kernel
theorem det_poly_ok : ∀ t : Fin 49,
    Bi.eq (detP (triA t) (triB t) (triC t)) (times qFacP (scalePoly (sgn t) (DPoly t))) = true := by decide +kernel


private lemma r_eq_val (x y : ℝ) : val x y rP = rHi x y := rfl
private lemma gNum_eq_val (x y : ℝ) : val x y gNumP = gNumHi := by simp [gNumP, gNumHi, val, atR]
private lemma gDen_eq_val (x y : ℝ) : val x y gDenP = gDenHi x y := rfl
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
    pt x y k = xy (val x y (pX k) / rHi x y) (val x y (pY k) / rHi x y) := by
  have hr := (rHi_pos hx hy).ne'
  have hpx := Bi.verified _ _ (pX_ok k) x y
  have hpy := Bi.verified _ _ (pY_ok k) x y
  have hval_nil : val x y [] = 0 := rfl
  have hr' : val x y rP ≠ 0 := hr
  rw [hpx, hpy]
  fin_cases k
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxHi_eq_div hx hy])
    all_goals (try rw [syHi_eq_div hx hy])
    all_goals (try rw [vHi_eq_div hx hy])
    all_goals (try unfold uHi)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rHi, uRHi, vRHi, sxRHi, syRHi, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxHi_eq_div hx hy])
    all_goals (try rw [syHi_eq_div hx hy])
    all_goals (try rw [vHi_eq_div hx hy])
    all_goals (try unfold uHi)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rHi, uRHi, vRHi, sxRHi, syRHi, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxHi_eq_div hx hy])
    all_goals (try rw [syHi_eq_div hx hy])
    all_goals (try rw [vHi_eq_div hx hy])
    all_goals (try unfold uHi)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rHi, uRHi, vRHi, sxRHi, syRHi, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxHi_eq_div hx hy])
    all_goals (try rw [syHi_eq_div hx hy])
    all_goals (try rw [vHi_eq_div hx hy])
    all_goals (try unfold uHi)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rHi, uRHi, vRHi, sxRHi, syRHi, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxHi_eq_div hx hy])
    all_goals (try rw [syHi_eq_div hx hy])
    all_goals (try rw [vHi_eq_div hx hy])
    all_goals (try unfold uHi)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rHi, uRHi, vRHi, sxRHi, syRHi, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxHi_eq_div hx hy])
    all_goals (try rw [syHi_eq_div hx hy])
    all_goals (try rw [vHi_eq_div hx hy])
    all_goals (try unfold uHi)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rHi, uRHi, vRHi, sxRHi, syRHi, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxHi_eq_div hx hy])
    all_goals (try rw [syHi_eq_div hx hy])
    all_goals (try rw [vHi_eq_div hx hy])
    all_goals (try unfold uHi)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rHi, uRHi, vRHi, sxRHi, syRHi, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxHi_eq_div hx hy])
    all_goals (try rw [syHi_eq_div hx hy])
    all_goals (try rw [vHi_eq_div hx hy])
    all_goals (try unfold uHi)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rHi, uRHi, vRHi, sxRHi, syRHi, Int.cast_ofNat]; try field_simp [hr']; try ring)

private lemma det_tri {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : Fin 49) :
    det (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 =
      gScaleHi x y * ((sgn t : ℝ) * val x y (DPoly t)) := by
  have h1 := Bi.verified _ _ (det_poly_ok t) x y
  have h2 := Bi.verified _ _ rSq_ok x y
  simp only [detP, times_apply, val_subP, val_scalePoly] at h1
  simp only [times_apply, gNum_eq_val, r_eq_val, gDen_eq_val] at h2
  have hr := (rHi_pos hx hy).ne'
  have hg := (gDenHi_pos hx hy).ne'
  dsimp only [triPts]
  rw [pt_eq hx hy, pt_eq hx hy, pt_eq hx hy, det_xy_div hr, gScaleHi]
  field_simp [hr, hg]
  rw [h1]; linear_combination -((sgn t : ℝ) * val x y (DPoly t)) * h2

private lemma D_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : Fin 49) : val x y (DPoly t) ≠ 0 :=
  (val_pos_of_anyPos hx hy (DPoly t) (D_nn t) (D_pos_b t)).ne'
private lemma sgn_pm (t : Fin 49) : sgn t = 1 ∨ sgn t = -1 := by revert t; decide +kernel

def triIdx (t : Fin 49) : Fin 8 × Fin 8 × Fin 8 := (triA t, triB t, triC t)

def xIdx (r : Fin 17) (i : Fin 5) : Fin 8 := match r.1, i.1 with
  | 0, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 0, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 0, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 0, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 0, 4 => ⟨6, of_decide_eq_true rfl⟩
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
  | 3, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 3, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 3, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 3, 4 => ⟨7, of_decide_eq_true rfl⟩
  | 4, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 4, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 4, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 4, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 4, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 5, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 5, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 5, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 5, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 5, 4 => ⟨7, of_decide_eq_true rfl⟩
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
  | 15, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 15, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 15, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 15, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 15, 4 => ⟨7, of_decide_eq_true rfl⟩
  | 16, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 16, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 16, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 16, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 16, 4 => ⟨7, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩

def yIdx (r : Fin 17) (i : Fin 5) : Fin 8 := match r.1, i.1 with
  | 0, 0 => ⟨6, of_decide_eq_true rfl⟩
  | 0, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 0, 2 => ⟨5, of_decide_eq_true rfl⟩
  | 0, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 0, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 1, 0 => ⟨5, of_decide_eq_true rfl⟩
  | 1, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 1, 2 => ⟨6, of_decide_eq_true rfl⟩
  | 1, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 1, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 2, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 2, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 2, 2 => ⟨5, of_decide_eq_true rfl⟩
  | 2, 3 => ⟨6, of_decide_eq_true rfl⟩
  | 2, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 3, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 3, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 3, 2 => ⟨0, of_decide_eq_true rfl⟩
  | 3, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 3, 4 => ⟨1, of_decide_eq_true rfl⟩
  | 4, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 4, 1 => ⟨5, of_decide_eq_true rfl⟩
  | 4, 2 => ⟨6, of_decide_eq_true rfl⟩
  | 4, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 4, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 5, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 5, 1 => ⟨7, of_decide_eq_true rfl⟩
  | 5, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 5, 3 => ⟨1, of_decide_eq_true rfl⟩
  | 5, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 6, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 6, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 6, 2 => ⟨7, of_decide_eq_true rfl⟩
  | 6, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 6, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 7, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 7, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 7, 2 => ⟨6, of_decide_eq_true rfl⟩
  | 7, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 7, 4 => ⟨5, of_decide_eq_true rfl⟩
  | 8, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 8, 1 => ⟨7, of_decide_eq_true rfl⟩
  | 8, 2 => ⟨0, of_decide_eq_true rfl⟩
  | 8, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 8, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 9, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 9, 1 => ⟨7, of_decide_eq_true rfl⟩
  | 9, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 9, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 9, 4 => ⟨2, of_decide_eq_true rfl⟩
  | 10, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 10, 1 => ⟨7, of_decide_eq_true rfl⟩
  | 10, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 10, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 10, 4 => ⟨1, of_decide_eq_true rfl⟩
  | 11, 0 => ⟨4, of_decide_eq_true rfl⟩
  | 11, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 11, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 11, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 11, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 12, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 12, 1 => ⟨7, of_decide_eq_true rfl⟩
  | 12, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 12, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 12, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 13, 0 => ⟨4, of_decide_eq_true rfl⟩
  | 13, 1 => ⟨7, of_decide_eq_true rfl⟩
  | 13, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 13, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 13, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 14, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 14, 1 => ⟨7, of_decide_eq_true rfl⟩
  | 14, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 14, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 14, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 15, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 15, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 15, 2 => ⟨0, of_decide_eq_true rfl⟩
  | 15, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 15, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 16, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 16, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 16, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 16, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 16, 4 => ⟨0, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩

def zIdx (r : Fin 17) (i : Fin 5) : Fin 8 := match r.1, i.1 with
  | 0, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 0, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 0, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 0, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 0, 4 => ⟨7, of_decide_eq_true rfl⟩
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
  | 3, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 3, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 3, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 3, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 4, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 4, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 4, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 4, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 4, 4 => ⟨7, of_decide_eq_true rfl⟩
  | 5, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 5, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 5, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 5, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 5, 4 => ⟨6, of_decide_eq_true rfl⟩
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
  | 15, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 15, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 15, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 15, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 15, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 16, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 16, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 16, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 16, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 16, 4 => ⟨6, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩

def Xblk (x y : ℝ) (r : Fin 17) (i : Fin 5) : E := pt x y (xIdx r i)
def Yblk (x y : ℝ) (r : Fin 17) (i : Fin 5) : E := pt x y (yIdx r i)
def Zblk (x y : ℝ) (r : Fin 17) (i : Fin 5) : E := pt x y (zIdx r i)

private lemma cols_Hi {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (![O, C 1 (uHi x y), D 1 (vHi y), xy (sx (uHi x y) (vHi y) - 1 - vHi y) 0, xy 0 (sy (uHi x y) (vHi y) - 1 - uHi x y)] ∈ Slice5 (uHi x y) (vHi y)) ∧
    (![O, B 1, C 1 (uHi x y), E₀ 1, xy (sx (uHi x y) (vHi y) - 2) (sy (uHi x y) (vHi y) - 1 - uHi x y)] ∈ Slice5 (uHi x y) (vHi y)) := by
  have hu := uHi_pos hx hy; have hu1 := uHi_lt_one hx hy
  have hv := vHi_pos hy; have hv1 := vHi_lt_one hy
  have hb := bounds_Hi hx hy
  have hsy_gt := sy_gt_one_add_u hu hu1 hv hv1
  have hsx_lt := sx_lt_three hu hu1 hv hv1
  exact ⟨col_OCD_axis hu hu1 hv hv1 (by linarith) hb.2.1 hsy_gt.le hb.2.2,
    col_ABCE hu hu1 hv hv1 hb.1 hsx_lt.le hsy_gt.le hb.2.2 (bevel_qD hu hu1 hv hv1).le⟩

def baseCol0 : Fin 5 → Fin 8 := ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
def baseCol1 : Fin 5 → Fin 8 := ![⟨0, of_decide_eq_true rfl⟩, ⟨1, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩]

def XblkWhich (r : Fin 17) : Bool := match r.1 with
  | 0 => true
  | 1 => true
  | 2 => true
  | 3 => false
  | 4 => true
  | 5 => false
  | 6 => false
  | 7 => true
  | 8 => false
  | 9 => false
  | 10 => false
  | 11 => false
  | 12 => false
  | 13 => false
  | 14 => false
  | 15 => false
  | _ => false
def XblkPerm (r : Fin 17) (i : Fin 5) : Fin 5 := match r.1, i.1 with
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
  | 15, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 15, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 15, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 15, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 15, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 16, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 16, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 16, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 16, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 16, 4 => ⟨4, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩
private theorem Xblk_perm_inj : ∀ r : Fin 17, ∀ i j : Fin 5, XblkPerm r i = XblkPerm r j → i = j := by decide +kernel
private theorem Xblk_perm_eq : ∀ r : Fin 17, ∀ i : Fin 5, xIdx r i = (if XblkWhich r then baseCol0 else baseCol1) (XblkPerm r i) := by decide +kernel
private lemma Xblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 17) :
    Xblk x y r ∈ Slice5 (uHi x y) (vHi y) := by
  have hbase := cols_Hi hx hy
  have hb : (fun i => pt x y ((if XblkWhich r then baseCol0 else baseCol1) i)) ∈ Slice5 (uHi x y) (vHi y) := by
    cases hw : XblkWhich r <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · convert hbase.2 using 1; ext i; fin_cases i <;> rfl
    · convert hbase.1 using 1; ext i; fin_cases i <;> rfl
  exact slice5_of_perm (pt x y) _ (xIdx r) hb (XblkPerm r) (Xblk_perm_inj r) (Xblk_perm_eq r)

def YblkWhich (r : Fin 17) : Bool := match r.1 with
  | 0 => true
  | 1 => true
  | 2 => true
  | 3 => false
  | 4 => true
  | 5 => false
  | 6 => false
  | 7 => true
  | 8 => false
  | 9 => false
  | 10 => false
  | 11 => false
  | 12 => false
  | 13 => false
  | 14 => false
  | 15 => false
  | _ => false
def YblkPerm (r : Fin 17) (i : Fin 5) : Fin 5 := match r.1, i.1 with
  | 0, 0 => ⟨4, of_decide_eq_true rfl⟩
  | 0, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 0, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 0, 3 => ⟨1, of_decide_eq_true rfl⟩
  | 0, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 1, 0 => ⟨3, of_decide_eq_true rfl⟩
  | 1, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 1, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 1, 3 => ⟨1, of_decide_eq_true rfl⟩
  | 1, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 2, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 2, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 2, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 2, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 2, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 3, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 3, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 3, 2 => ⟨0, of_decide_eq_true rfl⟩
  | 3, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 3, 4 => ⟨1, of_decide_eq_true rfl⟩
  | 4, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 4, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 4, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 4, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 4, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 5, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 5, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 5, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 5, 3 => ⟨1, of_decide_eq_true rfl⟩
  | 5, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 6, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 6, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 6, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 6, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 6, 4 => ⟨3, of_decide_eq_true rfl⟩
  | 7, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 7, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 7, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 7, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 7, 4 => ⟨3, of_decide_eq_true rfl⟩
  | 8, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 8, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 8, 2 => ⟨0, of_decide_eq_true rfl⟩
  | 8, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 8, 4 => ⟨3, of_decide_eq_true rfl⟩
  | 9, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 9, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 9, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 9, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 9, 4 => ⟨2, of_decide_eq_true rfl⟩
  | 10, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 10, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 10, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 10, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 10, 4 => ⟨1, of_decide_eq_true rfl⟩
  | 11, 0 => ⟨3, of_decide_eq_true rfl⟩
  | 11, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 11, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 11, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 11, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 12, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 12, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 12, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 12, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 12, 4 => ⟨3, of_decide_eq_true rfl⟩
  | 13, 0 => ⟨3, of_decide_eq_true rfl⟩
  | 13, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 13, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 13, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 13, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 14, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 14, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 14, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 14, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 14, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 15, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 15, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 15, 2 => ⟨0, of_decide_eq_true rfl⟩
  | 15, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 15, 4 => ⟨3, of_decide_eq_true rfl⟩
  | 16, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 16, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 16, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 16, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 16, 4 => ⟨0, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩
private theorem Yblk_perm_inj : ∀ r : Fin 17, ∀ i j : Fin 5, YblkPerm r i = YblkPerm r j → i = j := by decide +kernel
private theorem Yblk_perm_eq : ∀ r : Fin 17, ∀ i : Fin 5, yIdx r i = (if YblkWhich r then baseCol0 else baseCol1) (YblkPerm r i) := by decide +kernel
private lemma Yblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 17) :
    Yblk x y r ∈ Slice5 (uHi x y) (vHi y) := by
  have hbase := cols_Hi hx hy
  have hb : (fun i => pt x y ((if YblkWhich r then baseCol0 else baseCol1) i)) ∈ Slice5 (uHi x y) (vHi y) := by
    cases hw : YblkWhich r <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · convert hbase.2 using 1; ext i; fin_cases i <;> rfl
    · convert hbase.1 using 1; ext i; fin_cases i <;> rfl
  exact slice5_of_perm (pt x y) _ (yIdx r) hb (YblkPerm r) (Yblk_perm_inj r) (Yblk_perm_eq r)

def ZblkWhich (r : Fin 17) : Bool := match r.1 with
  | 0 => false
  | 1 => false
  | 2 => false
  | 3 => true
  | 4 => false
  | 5 => true
  | 6 => true
  | 7 => false
  | 8 => true
  | 9 => true
  | 10 => true
  | 11 => true
  | 12 => true
  | 13 => true
  | 14 => true
  | 15 => true
  | _ => true
def ZblkPerm (r : Fin 17) (i : Fin 5) : Fin 5 := match r.1, i.1 with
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
  | 15, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 15, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 15, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 15, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 15, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 16, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 16, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 16, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 16, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 16, 4 => ⟨4, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩
private theorem Zblk_perm_inj : ∀ r : Fin 17, ∀ i j : Fin 5, ZblkPerm r i = ZblkPerm r j → i = j := by decide +kernel
private theorem Zblk_perm_eq : ∀ r : Fin 17, ∀ i : Fin 5, zIdx r i = (if ZblkWhich r then baseCol0 else baseCol1) (ZblkPerm r i) := by decide +kernel
private lemma Zblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 17) :
    Zblk x y r ∈ Slice5 (uHi x y) (vHi y) := by
  have hbase := cols_Hi hx hy
  have hb : (fun i => pt x y ((if ZblkWhich r then baseCol0 else baseCol1) i)) ∈ Slice5 (uHi x y) (vHi y) := by
    cases hw : ZblkWhich r <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · convert hbase.2 using 1; ext i; fin_cases i <;> rfl
    · convert hbase.1 using 1; ext i; fin_cases i <;> rfl
  exact slice5_of_perm (pt x y) _ (zIdx r) hb (ZblkPerm r) (Zblk_perm_inj r) (Zblk_perm_eq r)

private lemma det_tri_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : Fin 49) :
    det (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 ≠ 0 := by
  rw [det_tri hx hy t]
  have hg := (gScaleHi_pos hx hy).ne'
  have hs : (sgn t : ℝ) ≠ 0 := by rcases sgn_pm t with h | h <;> simp [h]
  exact mul_ne_zero hg (mul_ne_zero hs (D_ne hx hy t))

private theorem slot_perm_ok : ∀ (r : Fin 17) (i j : Fin 5), (match slot r i j with | none => true | some t => isPerm3 (triIdx t) (xIdx r i, yIdx r i, zIdx r j)) = true := by decide +kernel

private lemma det_slot_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 17) (i j : Fin 5) (t : Fin 49)
    (hs : slot r i j = some t) : det (Xblk x y r i) (Yblk x y r i) (Zblk x y r j) ≠ 0 := by
  have hp := slot_perm_ok r i j; rw [hs] at hp
  exact det_ne_of_isPerm3 (pt x y) hp (det_tri_ne hx hy t)

private lemma circ_slot_eq {x y : ℝ} (r : Fin 17) (i j : Fin 5) (t : Fin 49)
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

def edgeTerms (e : Fin 26) : List (Fin 49 × ℤ) := match e.1 with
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
  | 12 => [(⟨6, of_decide_eq_true rfl⟩, 1), (⟨19, of_decide_eq_true rfl⟩, 1), (⟨32, of_decide_eq_true rfl⟩, -1), (⟨36, of_decide_eq_true rfl⟩, 1), (⟨37, of_decide_eq_true rfl⟩, 1)]
  | 13 => [(⟨7, of_decide_eq_true rfl⟩, -1), (⟨20, of_decide_eq_true rfl⟩, 1), (⟨33, of_decide_eq_true rfl⟩, -1), (⟨36, of_decide_eq_true rfl⟩, -1), (⟨38, of_decide_eq_true rfl⟩, -1), (⟨39, of_decide_eq_true rfl⟩, -1)]
  | 14 => [(⟨8, of_decide_eq_true rfl⟩, 1), (⟨21, of_decide_eq_true rfl⟩, 1), (⟨34, of_decide_eq_true rfl⟩, -1), (⟨37, of_decide_eq_true rfl⟩, -1), (⟨38, of_decide_eq_true rfl⟩, 1)]
  | 15 => [(⟨9, of_decide_eq_true rfl⟩, 1), (⟨22, of_decide_eq_true rfl⟩, 1), (⟨35, of_decide_eq_true rfl⟩, -1), (⟨39, of_decide_eq_true rfl⟩, 1)]
  | 16 => [(⟨10, of_decide_eq_true rfl⟩, 1), (⟨23, of_decide_eq_true rfl⟩, 1), (⟨32, of_decide_eq_true rfl⟩, 1), (⟨40, of_decide_eq_true rfl⟩, 1), (⟨41, of_decide_eq_true rfl⟩, 1), (⟨42, of_decide_eq_true rfl⟩, 1)]
  | 17 => [(⟨11, of_decide_eq_true rfl⟩, -1), (⟨24, of_decide_eq_true rfl⟩, 1), (⟨33, of_decide_eq_true rfl⟩, 1), (⟨40, of_decide_eq_true rfl⟩, -1), (⟨43, of_decide_eq_true rfl⟩, -1)]
  | 18 => [(⟨12, of_decide_eq_true rfl⟩, 1), (⟨25, of_decide_eq_true rfl⟩, 1), (⟨34, of_decide_eq_true rfl⟩, 1), (⟨41, of_decide_eq_true rfl⟩, -1), (⟨44, of_decide_eq_true rfl⟩, 1)]
  | 19 => [(⟨26, of_decide_eq_true rfl⟩, 1), (⟨35, of_decide_eq_true rfl⟩, 1), (⟨42, of_decide_eq_true rfl⟩, -1), (⟨43, of_decide_eq_true rfl⟩, 1), (⟨44, of_decide_eq_true rfl⟩, -1)]
  | 20 => [(⟨13, of_decide_eq_true rfl⟩, -1), (⟨27, of_decide_eq_true rfl⟩, 1), (⟨36, of_decide_eq_true rfl⟩, 1), (⟨40, of_decide_eq_true rfl⟩, 1), (⟨45, of_decide_eq_true rfl⟩, -1), (⟨46, of_decide_eq_true rfl⟩, 1)]
  | 21 => [(⟨2, of_decide_eq_true rfl⟩, 1), (⟨6, of_decide_eq_true rfl⟩, 1), (⟨10, of_decide_eq_true rfl⟩, 1), (⟨13, of_decide_eq_true rfl⟩, 1), (⟨14, of_decide_eq_true rfl⟩, 1), (⟨28, of_decide_eq_true rfl⟩, 1), (⟨37, of_decide_eq_true rfl⟩, 1), (⟨41, of_decide_eq_true rfl⟩, 1), (⟨45, of_decide_eq_true rfl⟩, 1), (⟨47, of_decide_eq_true rfl⟩, 1)]
  | 22 => [(⟨14, of_decide_eq_true rfl⟩, -1), (⟨42, of_decide_eq_true rfl⟩, 1), (⟨46, of_decide_eq_true rfl⟩, -1), (⟨47, of_decide_eq_true rfl⟩, -1)]
  | 23 => [(⟨15, of_decide_eq_true rfl⟩, 1), (⟨29, of_decide_eq_true rfl⟩, -1), (⟨38, of_decide_eq_true rfl⟩, -1), (⟨45, of_decide_eq_true rfl⟩, -1), (⟨48, of_decide_eq_true rfl⟩, -1)]
  | 24 => [(⟨16, of_decide_eq_true rfl⟩, 1), (⟨30, of_decide_eq_true rfl⟩, -1), (⟨39, of_decide_eq_true rfl⟩, -1), (⟨43, of_decide_eq_true rfl⟩, -1), (⟨46, of_decide_eq_true rfl⟩, 1), (⟨48, of_decide_eq_true rfl⟩, 1)]
  | _ => [(⟨17, of_decide_eq_true rfl⟩, -1), (⟨31, of_decide_eq_true rfl⟩, -1), (⟨44, of_decide_eq_true rfl⟩, 1), (⟨47, of_decide_eq_true rfl⟩, 1), (⟨48, of_decide_eq_true rfl⟩, -1)]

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
private theorem used_tri : ∀ t : Fin 49, usedPair (triIdx t).1 (triIdx t).2.1 = true ∧ usedPair (triIdx t).2.1 (triIdx t).2.2 = true ∧ usedPair (triIdx t).2.2 (triIdx t).1 = true := by decide +kernel
private theorem seg_diag : ∀ (u : Fin 8) (e : Fin 26), segInc u u e = 0 := by decide +kernel
private theorem seg_skew : ∀ (u v : Fin 8) (e : Fin 26), segInc v u e = -segInc u v e := by decide +kernel
private theorem direct_ok : ∀ (u v : Fin 8), (match directEdge u v with | none => true | some e0 => decide (edgeArr e0 = (u, v))) = true := by decide +kernel
private theorem tri_inc_ok : ∀ (t : Fin 49) (e : Fin 26), listWeight (edgeTerms e) t = sgn t * (segInc (triIdx t).1 (triIdx t).2.1 e + segInc (triIdx t).2.1 (triIdx t).2.2 e + segInc (triIdx t).2.2 (triIdx t).1 e) := by decide +kernel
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
    ∑ t : Fin 49, (sgn t : ℝ) * val x y (CPoly t) *
        circulation F (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 =
      (5 : ℝ) * val x y WPoly * boundary F O (B 1) (C 1 (uHi x y)) (D 1 (vHi y)) (E₀ 1) := by
  have hskew : ∀ a b, F b a = -F a b := fun a b => by linarith only [hF.1 a b]
  have hval_nil : val x y [] = 0 := rfl
  have hb := bounds_Hi hx hy
  have hv1 := vHi_lt_one hy
  have hsy_gt := sy_gt_one_add_u (uHi_pos hx hy) (uHi_lt_one hx hy) (vHi_pos hy) (vHi_lt_one hy)
  have h5_seg : pt x y 5 ∈ segment ℝ (pt x y 0) (pt x y 1) := by
    refine ⟨1 - (sx (uHi x y) (vHi y) - 1 - vHi y), sx (uHi x y) (vHi y) - 1 - vHi y, by linarith, by linarith, by ring, ?_⟩
    ext j; fin_cases j <;> simp [pt, O, B, xy, PiLp.add_apply, PiLp.smul_apply]
  have h6_seg : pt x y 6 ∈ segment ℝ (pt x y 0) (pt x y 4) := by
    refine ⟨1 - (sy (uHi x y) (vHi y) - 1 - uHi x y), sy (uHi x y) (vHi y) - 1 - uHi x y, by linarith, by linarith, by ring, ?_⟩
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
  change ∑ t : Fin 49, (sgn t : ℝ) * val x y (CPoly t) *
      circulation F (pt x y (triIdx t).1) (pt x y (triIdx t).2.1) (pt x y (triIdx t).2.2) =
    (5 : ℝ) * val x y WPoly * boundary F (pt x y 0) (pt x y 1) (pt x y 2) (pt x y 3) (pt x y 4)
  exact edge_balance_fast (pt x y) triIdx sgn CPoly WPoly edgeF _ segInc usedPair edgeTerms bDir F used_tri hseg tri_inc_ok hedge hbdry

theorem a2half_open {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Published (Skew.beveled 1 (uHi x y) (vHi y)) 5 := by
  have hsz := bevel_size (uHi_pos hx hy) (uHi_lt_one hx hy) (vHi_pos hy) (vHi_lt_one hy)
  exact published_of_shared hsz.pent hsz.order.cycle hx.le hy.le (gScaleHi_pos hx hy)
    (Xblk x y) (Yblk x y) (Zblk x y) (Xblk_mem hx hy) (Yblk_mem hx hy) (Zblk_mem hx hy)
    MPoly TrPoly M_nn M_row M_col (triPts x y) sgn sgn_pm DPoly CPoly
    (det_tri hx hy) (D_ne hx hy) slot slot_none_zero (det_slot_ne hx hy)
    circ_slot_eq agg_ok WPoly (val_pos_of_anyPos hx hy WPoly W_nn W_pos_b) (edge_balance hx hy)

private lemma sx_inj_u {u₁ u₂ v : ℝ} (hu₁ : 0 < u₁) (hu₁1 : u₁ < 1) (hu₂ : 0 < u₂) (hu₂1 : u₂ < 1)
    (hv : 0 < v) (hv1 : v < 1) (h : sx u₁ v = sx u₂ v) : u₁ = u₂ := by
  have hD1 := denUV_pos hu₁ hu₁1 hv hv1; have hD2 := denUV_pos hu₂ hu₂1 hv hv1
  have hfx : fx u₁ v = fx u₂ v := by unfold sx at h; linarith
  unfold fx at hfx; rw [div_eq_div_iff hD1.ne' hD2.ne'] at hfx
  have hfac : (u₁ - u₂) * (1 - v) * (1 + 2 * v) = 0 := by
    unfold denUV at hfx; linarith [show (u₁ + v ^ 2 * (1 - u₁)) * (1 + u₂ + v - u₂ * v) - (u₂ + v ^ 2 * (1 - u₂)) * (1 + u₁ + v - u₁ * v) = (u₁ - u₂) * (1 - v) * (1 + 2 * v) by ring]
  have hp1 : 0 < 1 - v := sub_pos.mpr hv1
  have hp2 : 0 < 1 + 2 * v := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · rcases mul_eq_zero.mp h1 with h3 | h4 <;> linarith
  · linarith

lemma sx_lt_five_half {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    sx u v < 5 / 2 := by
  have hD := denUV_pos hu hu1 hv hv1
  unfold sx fx; have h1 : (u + v ^ 2 * (1 - u)) / denUV u v < 1 / 2 := by
    rw [div_lt_div_iff₀ hD (by norm_num)]; unfold denUV
    have hid : 1 * (1 + u + v - u * v) - (u + v ^ 2 * (1 - u)) * 2 = (1 - u) * (1 + v - 2 * v ^ 2) := by ring
    have hp : 0 < (1 - u) * (1 + v - 2 * v ^ 2) := mul_pos (sub_pos.mpr hu1) (by nlinarith only [hv, hv1])
    linarith
  linarith

lemma sx_gt_two_add_half_v {u v : ℝ} (hu1 : u < 1) (hv_lo : 1 / 2 ≤ v) (hvu : v ≤ u) :
    2 + v / 2 < sx u v := by
  have hv0 : 0 < v := by linarith
  have hv1 : v < 1 := lt_of_le_of_lt hvu hu1
  have hu0 : 0 < u := lt_of_lt_of_le hv0 hvu
  have hD := denUV_pos hu0 hu1 hv0 hv1
  unfold sx fx
  have hmul : 0 < denUV u v * (6 * (5 * (1 + (u + v ^ 2 * (1 - u)) / denUV u v) / 3 - (2 + v / 2))) := by
    have hid : denUV u v * (6 * (5 * (1 + (u + v ^ 2 * (1 - u)) / denUV u v) / 3 - (2 + v / 2))) =
        (1 - v) * ((8 + 7 * v) * (u - v) + (7 * v ^ 2 + v - 2)) := by
      field_simp [hD.ne']; unfold denUV; ring
    rw [hid]
    have h1 : 0 < 1 - v := sub_pos.mpr hv1
    have h2 : 0 ≤ (8 + 7 * v) * (u - v) := mul_nonneg (by linarith) (sub_nonneg.mpr hvu)
    have h3 : 0 < 7 * v ^ 2 + v - 2 := by linarith only [hv_lo, sq_nonneg (v-1/2)]
    exact mul_pos h1 (add_pos_of_nonneg_of_pos h2 h3)
  have hpos : 0 < 6 * (5 * (1 + (u + v ^ 2 * (1 - u)) / denUV u v) / 3 - (2 + v / 2)) := by nlinarith only [hmul, hD]
  linarith

theorem five_a2half_open {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv_lo : 1 / 2 < v) (hv1 : v < 1)
    (hlo : 2 + v / 2 < sx u v) : Published (Skew.beveled 1 u v) 5 := by
  have hhi := sx_lt_five_half hu hu1 (by linarith) hv1
  let y : ℝ := (2 * v - 1) / (2 * (1 - v))
  have hy : 0 < y := div_pos (by linarith) (by linarith)
  have hv_eq : vHi y = v := by
    have h1 : 2 * (1 - v) ≠ 0 := by linarith
    have h1y : 2 * (1 + y) ≠ 0 := by positivity
    have hy_mul : y * (2 * (1 - v)) = 2 * v - 1 := div_mul_cancel₀ _ h1
    unfold vHi; rw [div_eq_iff h1y]
    calc 1 + 2 * y = 2 * v + (2 * y - (2 * v - 1)) := by ring
      _ = 2 * v + (2 * y - y * (2 * (1 - v))) := by rw [← hy_mul]
      _ = v * (2 * (1 + y)) := by ring
  let x : ℝ := (sx u v - (2 + v / 2)) / (5 / 2 - sx u v)
  have hx : 0 < x := div_pos (by linarith) (by linarith)
  have hsx_eq : sx (uHi x y) v = sx u v := by
    rw [← hv_eq, sxHi_eq_div hx hy]
    have hr := (rHi_pos hx hy).ne'
    have hid : sxRHi x y / rHi x y = (2 + vHi y / 2 + x * (5 / 2)) / (1 + x) := by
      rw [vHi_eq_div hx hy]; have h1 : 1 + x ≠ 0 := by linarith
      have hok := Bi.verified _ _ sxHi_hid_ok x y; have ha : val x y [[1], [1]] = 1 + x := by simp [val, atR]
      have hb : val x y [[0], [5]] = 5 * x := by simp [val, atR]; ring
      simp only [times_apply, plus_apply, val_scalePoly, ha, hb, Int.cast_ofNat] at hok; change 2 * sxRHi x y * (1 + x) = (4 * rHi x y + vRHi x y) + 5 * x * rHi x y at hok; field_simp [hr, h1]; linear_combination hok
    have hb : 5 / 2 - sx u v ≠ 0 := by linarith
    have hx_mul : x * (5 / 2 - sx u v) = sx u v - (2 + v / 2) := div_mul_cancel₀ _ hb
    have h1x : 1 + x ≠ 0 := by linarith
    rw [hid, hv_eq, div_eq_iff h1x]
    calc 2 + v / 2 + x * (5 / 2)
        = sx u v + (x * (5 / 2) - (sx u v - (2 + v / 2))) := by ring
      _ = sx u v + (x * (5 / 2) - x * (5 / 2 - sx u v)) := by rw [← hx_mul]
      _ = sx u v * (1 + x) := by ring
  have hu_eq : uHi x y = u := sx_inj_u (uHi_pos hx hy) (uHi_lt_one hx hy) hu hu1 (by linarith) hv1 hsx_eq
  simpa [hu_eq, hv_eq] using a2half_open hx hy

/-- Five-copy complete mixability on the entire upper square `1/2 ≤ u, v < 1`! -/
theorem five_upper_square {u v : ℝ} (hu_lo : 1 / 2 ≤ u) (hu1 : u < 1) (hv_lo : 1 / 2 ≤ v) (hv1 : v < 1) :
    Published (Skew.beveled 1 u v) 5 := by
  -- Reduce to v ≤ u by coordinate exchange, then use bevel_closure from the open interior 1/2 < v, v < u < 1!
  suffices h : ∀ {a b : ℝ}, 1 / 2 ≤ a → a < 1 → 1 / 2 ≤ b → b ≤ a → Published (Skew.beveled 1 a b) 5 by
    rcases le_total v u with hvu | huv
    · exact h hu_lo hu1 hv_lo hvu
    · exact exchange_n (h hv_lo hv1 hu_lo huv)
  intro a b ha_lo ha1 hb_lo hba
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < 1 ∧ 1 / 2 < p.2 ∧ p.2 < 1 ∧ 2 + p.2 / 2 < sx p.1 p.2}
  refine bevel_closure (S := S) (fun p hp => ⟨hp.1, hp.2.1, by linarith [hp.2.2.1], hp.2.2.2.1,
    five_a2half_open hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2⟩) (by linarith) ha1 (by linarith) (lt_of_le_of_lt hba ha1) ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := min (ε / 2) ((1 - a) / 2)
  have ht : 0 < t := lt_min (by positivity) (by linarith)
  have ha'1 : a + t < 1 := by linarith [min_le_right (ε / 2) ((1 - a) / 2)]
  have hb'lo : 1 / 2 < b + t := by linarith
  have hb'a' : b + t ≤ a + t := by linarith
  refine ⟨(a + t, b + t), ⟨by linarith, ha'1, hb'lo, lt_of_le_of_lt hb'a' ha'1,
    sx_gt_two_add_half_v ha'1 hb'lo.le hb'a'⟩, ?_⟩
  rw [dist_comm, Prod.dist_eq, max_lt_iff]; dsimp only
  constructor <;> (rw [Real.dist_eq]; simp only [add_sub_cancel_left, abs_of_pos ht]; linarith [min_le_left (ε / 2) ((1 - a) / 2)])

end PentMix.Table.Param.SkewFiveA2Half
