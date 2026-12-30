import SkewFiveSliverData
import SkewAxis
import SkewStrip

/-! End-to-end proof of 5-copy complete mixability for the open range 0 < v < 1/5, 49/25 < sx < 2. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.SkewFiveSliver
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open PentMix.Table.Param.SkewOut PentMix.Table.Param.SkewFive
open PentMix.Table.Param.SkewFiveFast PentMix.Table.Param.SkewAxis
open PentMix.Table.Param.Bi PentMix.Table.Param.Birkhoff Normalize

open PentMix.Table.Param.SkewStrip

def rP : Poly := [[64375, 286000, 469725, 337700, 89600], [126875, 564125, 927225, 667075, 177100], [62500, 278125, 457500, 329375, 87500]]
def uRP : Poly := [[13750, 63250, 105225, 74450, 18725], [29375, 135125, 225225, 160075, 40600], [15625, 71875, 120000, 85625, 21875]]
def vRP : Poly := [[0, 12875, 44325, 49620, 17920], [0, 25375, 87450, 97995, 35420], [0, 12500, 43125, 48375, 17500]]
def sxRP : Poly := [[126175, 560560, 920661, 661892, 175616], [251250, 1117125, 1836150, 1320975, 350700], [125000, 556250, 915000, 658750, 175000]]
def syRP : Poly := [[111325, 512095, 868335, 642560, 174995], [220625, 1014875, 1720875, 1273375, 346750], [109375, 503125, 853125, 631250, 171875]]
def gDenP : Poly := [[321875, 1430000, 2348625, 1688500, 448000], [956250, 4250625, 6984750, 5023875, 1333500], [946875, 4211250, 6923625, 4982250, 1323000], [312500, 1390625, 2287500, 1646875, 437500]]
def qFacP : Poly := [[12875, 57200, 93945, 67540, 17920], [12500, 55625, 91500, 65875, 17500]]
def gNumP : Poly := [[1]]

def rAX (x y : ℝ) : ℝ := val x y rP
def uRAX (x y : ℝ) : ℝ := val x y uRP
def vRAX (x y : ℝ) : ℝ := val x y vRP
def sxRAX (x y : ℝ) : ℝ := val x y sxRP
def syRAX (x y : ℝ) : ℝ := val x y syRP
def gNumAX : ℝ := 1
def gDenAX (x y : ℝ) : ℝ := val x y gDenP
def gScaleAX (x y : ℝ) : ℝ := gNumAX / gDenAX x y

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
lemma rAX_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < rAX x y := val_pos_of_anyPos hx hy rP rP_nn rP_pos_b
lemma gDenAX_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < gDenAX x y := val_pos_of_anyPos hx hy gDenP gDenP_nn gDenP_pos_b
lemma gScaleAX_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < gScaleAX x y := div_pos one_pos (gDenAX_pos hx hy)

def uAX (x y : ℝ) := uRAX x y / rAX x y
def vAX (x y : ℝ) := vRAX x y / rAX x y
lemma uAX_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < uAX x y :=
  div_pos (val_pos_of_anyPos hx hy uRP uRP_nn uRP_pos_b) (rAX_pos hx hy)
lemma uAX_lt_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : uAX x y < 1 := by
  rw [uAX, div_lt_one (rAX_pos hx hy)]
  have h := val_pos_of_anyPos hx hy (subP rP uRP) r_sub_uR_nn r_sub_uR_pos_b
  rw [val_subP] at h
  exact sub_pos.mp h
lemma vAX_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < vAX x y :=
  div_pos (val_pos_of_anyPos hx hy vRP vRP_nn vRP_pos_b) (rAX_pos hx hy)
private theorem diff_ok : nn (subP uRP vRP) = true := by decide +kernel
private theorem diff_pos : anyPos (subP uRP vRP) = true := by decide +kernel
lemma vAX_lt_uAX {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : vAX x y < uAX x y := by
  rw [vAX,uAX,div_lt_div_iff_of_pos_right (rAX_pos hx hy)]
  have h := val_pos_of_anyPos hx hy (subP uRP vRP) diff_ok diff_pos
  rw [val_subP] at h
  exact sub_pos.mp h
private theorem sxAX_ok : Bi.eq (scalePoly 3 (times sxRP (denPoly rP uRP vRP))) (scalePoly 5 (plus (times rP (denPoly rP uRP vRP)) (plus (times uRP (times rP rP)) (times (times vRP vRP) (subP rP uRP))))) = true := by decide +kernel
private theorem syAX_ok : Bi.eq (scalePoly 3 (times syRP (denPoly rP uRP vRP))) (scalePoly 5 (plus (times rP (denPoly rP uRP vRP)) (plus (times vRP (times rP rP)) (times (times uRP uRP) (subP rP vRP))))) = true := by decide +kernel
private lemma sxAX_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    sx (uAX x y) (vAX x y) = sxRAX x y / rAX x y :=
  sx_eq_div_of_poly rP uRP vRP sxRP (rAX_pos hx hy) (uAX_pos hx hy)
    (uAX_lt_one hx hy) (vAX_pos hx hy) ((vAX_lt_uAX hx hy).trans (uAX_lt_one hx hy)) sxAX_ok
private lemma syAX_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    sy (uAX x y) (vAX x y) = syRAX x y / rAX x y :=
  sy_eq_div_of_poly rP uRP vRP syRP (rAX_pos hx hy) (uAX_pos hx hy)
    (uAX_lt_one hx hy) (vAX_pos hx hy) ((vAX_lt_uAX hx hy).trans (uAX_lt_one hx hy)) syAX_ok

private theorem vEq : Bi.eq (times [[0,1]] rP) (times [[5,5]] vRP) = true := by decide +kernel
private theorem sEq : Bi.eq (times [[49],[50]] rP) (times [[25],[25]] sxRP) = true := by decide +kernel

lemma v_strip {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : vAX x y = stripV y := by
  have h := Bi.verified _ _ vEq x y
  have h₁ : val x y [[0,1]] = y := by simp [val,atR]
  have h₂ : val x y [[5,5]] = 5*(1+y) := by simp [val,atR]; ring
  rw [times_apply,times_apply,h₁,h₂] at h
  rw [vAX,stripV,div_eq_div_iff (rAX_pos hx hy).ne' (by positivity)]
  unfold rAX vRAX
  linear_combination -h

lemma s_strip {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    sx (uAX x y) (vAX x y) = stripS x := by
  have h := Bi.verified _ _ sEq x y
  have h₁ : val x y [[49],[50]] = 49+50*x := by simp [val,atR]; ring
  have h₂ : val x y [[25],[25]] = 25*(1+x) := by simp [val,atR]; ring
  rw [times_apply,times_apply,h₁,h₂] at h
  rw [sxAX_eq_div hx hy,stripS,div_eq_div_iff (rAX_pos hx hy).ne' (by positivity)]
  unfold rAX sxRAX
  linear_combination -h

lemma sx_le_two_AX {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : sx (uAX x y) (vAX x y) ≤ 2 :=
  (s_strip hx hy).trans_le (stripS_mem hx).2.le

def pt (x y : ℝ) : Fin 9 → E
  | 0 => O
  | 1 => B 1
  | 2 => C 1 (uAX x y)
  | 3 => D 1 (vAX x y)
  | 4 => E₀ 1
  | 5 => xy (sx (uAX x y) (vAX x y) - 1 - vAX x y) 0
  | 6 => xy 0 (sy (uAX x y) (vAX x y) - 1)
  | 7 => xy (sx (uAX x y) (vAX x y) - 1) 0
  | 8 => xy 0 (sy (uAX x y) (vAX x y) - 1 - uAX x y)

def triA (t : Fin 68) : Fin 9 := match t.1 with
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
  | 18 => ⟨0, of_decide_eq_true rfl⟩
  | 19 => ⟨0, of_decide_eq_true rfl⟩
  | 20 => ⟨0, of_decide_eq_true rfl⟩
  | 21 => ⟨0, of_decide_eq_true rfl⟩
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
  | 32 => ⟨1, of_decide_eq_true rfl⟩
  | 33 => ⟨1, of_decide_eq_true rfl⟩
  | 34 => ⟨1, of_decide_eq_true rfl⟩
  | 35 => ⟨1, of_decide_eq_true rfl⟩
  | 36 => ⟨1, of_decide_eq_true rfl⟩
  | 37 => ⟨1, of_decide_eq_true rfl⟩
  | 38 => ⟨1, of_decide_eq_true rfl⟩
  | 39 => ⟨2, of_decide_eq_true rfl⟩
  | 40 => ⟨2, of_decide_eq_true rfl⟩
  | 41 => ⟨2, of_decide_eq_true rfl⟩
  | 42 => ⟨2, of_decide_eq_true rfl⟩
  | 43 => ⟨2, of_decide_eq_true rfl⟩
  | 44 => ⟨2, of_decide_eq_true rfl⟩
  | 45 => ⟨2, of_decide_eq_true rfl⟩
  | 46 => ⟨2, of_decide_eq_true rfl⟩
  | 47 => ⟨2, of_decide_eq_true rfl⟩
  | 48 => ⟨2, of_decide_eq_true rfl⟩
  | 49 => ⟨2, of_decide_eq_true rfl⟩
  | 50 => ⟨2, of_decide_eq_true rfl⟩
  | 51 => ⟨3, of_decide_eq_true rfl⟩
  | 52 => ⟨3, of_decide_eq_true rfl⟩
  | 53 => ⟨3, of_decide_eq_true rfl⟩
  | 54 => ⟨3, of_decide_eq_true rfl⟩
  | 55 => ⟨3, of_decide_eq_true rfl⟩
  | 56 => ⟨3, of_decide_eq_true rfl⟩
  | 57 => ⟨3, of_decide_eq_true rfl⟩
  | 58 => ⟨3, of_decide_eq_true rfl⟩
  | 59 => ⟨3, of_decide_eq_true rfl⟩
  | 60 => ⟨4, of_decide_eq_true rfl⟩
  | 61 => ⟨4, of_decide_eq_true rfl⟩
  | 62 => ⟨4, of_decide_eq_true rfl⟩
  | 63 => ⟨4, of_decide_eq_true rfl⟩
  | 64 => ⟨5, of_decide_eq_true rfl⟩
  | 65 => ⟨5, of_decide_eq_true rfl⟩
  | 66 => ⟨5, of_decide_eq_true rfl⟩
  | _ => ⟨6, of_decide_eq_true rfl⟩
def triB (t : Fin 68) : Fin 9 := match t.1 with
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
  | 10 => ⟨2, of_decide_eq_true rfl⟩
  | 11 => ⟨3, of_decide_eq_true rfl⟩
  | 12 => ⟨3, of_decide_eq_true rfl⟩
  | 13 => ⟨3, of_decide_eq_true rfl⟩
  | 14 => ⟨3, of_decide_eq_true rfl⟩
  | 15 => ⟨3, of_decide_eq_true rfl⟩
  | 16 => ⟨4, of_decide_eq_true rfl⟩
  | 17 => ⟨4, of_decide_eq_true rfl⟩
  | 18 => ⟨5, of_decide_eq_true rfl⟩
  | 19 => ⟨5, of_decide_eq_true rfl⟩
  | 20 => ⟨6, of_decide_eq_true rfl⟩
  | 21 => ⟨7, of_decide_eq_true rfl⟩
  | 22 => ⟨2, of_decide_eq_true rfl⟩
  | 23 => ⟨2, of_decide_eq_true rfl⟩
  | 24 => ⟨2, of_decide_eq_true rfl⟩
  | 25 => ⟨2, of_decide_eq_true rfl⟩
  | 26 => ⟨2, of_decide_eq_true rfl⟩
  | 27 => ⟨2, of_decide_eq_true rfl⟩
  | 28 => ⟨3, of_decide_eq_true rfl⟩
  | 29 => ⟨3, of_decide_eq_true rfl⟩
  | 30 => ⟨3, of_decide_eq_true rfl⟩
  | 31 => ⟨4, of_decide_eq_true rfl⟩
  | 32 => ⟨4, of_decide_eq_true rfl⟩
  | 33 => ⟨4, of_decide_eq_true rfl⟩
  | 34 => ⟨4, of_decide_eq_true rfl⟩
  | 35 => ⟨5, of_decide_eq_true rfl⟩
  | 36 => ⟨6, of_decide_eq_true rfl⟩
  | 37 => ⟨6, of_decide_eq_true rfl⟩
  | 38 => ⟨7, of_decide_eq_true rfl⟩
  | 39 => ⟨3, of_decide_eq_true rfl⟩
  | 40 => ⟨3, of_decide_eq_true rfl⟩
  | 41 => ⟨3, of_decide_eq_true rfl⟩
  | 42 => ⟨3, of_decide_eq_true rfl⟩
  | 43 => ⟨3, of_decide_eq_true rfl⟩
  | 44 => ⟨4, of_decide_eq_true rfl⟩
  | 45 => ⟨4, of_decide_eq_true rfl⟩
  | 46 => ⟨5, of_decide_eq_true rfl⟩
  | 47 => ⟨5, of_decide_eq_true rfl⟩
  | 48 => ⟨5, of_decide_eq_true rfl⟩
  | 49 => ⟨6, of_decide_eq_true rfl⟩
  | 50 => ⟨6, of_decide_eq_true rfl⟩
  | 51 => ⟨4, of_decide_eq_true rfl⟩
  | 52 => ⟨4, of_decide_eq_true rfl⟩
  | 53 => ⟨4, of_decide_eq_true rfl⟩
  | 54 => ⟨4, of_decide_eq_true rfl⟩
  | 55 => ⟨5, of_decide_eq_true rfl⟩
  | 56 => ⟨5, of_decide_eq_true rfl⟩
  | 57 => ⟨6, of_decide_eq_true rfl⟩
  | 58 => ⟨6, of_decide_eq_true rfl⟩
  | 59 => ⟨7, of_decide_eq_true rfl⟩
  | 60 => ⟨5, of_decide_eq_true rfl⟩
  | 61 => ⟨5, of_decide_eq_true rfl⟩
  | 62 => ⟨5, of_decide_eq_true rfl⟩
  | 63 => ⟨6, of_decide_eq_true rfl⟩
  | 64 => ⟨6, of_decide_eq_true rfl⟩
  | 65 => ⟨6, of_decide_eq_true rfl⟩
  | 66 => ⟨7, of_decide_eq_true rfl⟩
  | _ => ⟨7, of_decide_eq_true rfl⟩
def triC (t : Fin 68) : Fin 9 := match t.1 with
  | 0 => ⟨2, of_decide_eq_true rfl⟩
  | 1 => ⟨3, of_decide_eq_true rfl⟩
  | 2 => ⟨4, of_decide_eq_true rfl⟩
  | 3 => ⟨6, of_decide_eq_true rfl⟩
  | 4 => ⟨8, of_decide_eq_true rfl⟩
  | 5 => ⟨3, of_decide_eq_true rfl⟩
  | 6 => ⟨4, of_decide_eq_true rfl⟩
  | 7 => ⟨5, of_decide_eq_true rfl⟩
  | 8 => ⟨6, of_decide_eq_true rfl⟩
  | 9 => ⟨7, of_decide_eq_true rfl⟩
  | 10 => ⟨8, of_decide_eq_true rfl⟩
  | 11 => ⟨4, of_decide_eq_true rfl⟩
  | 12 => ⟨5, of_decide_eq_true rfl⟩
  | 13 => ⟨6, of_decide_eq_true rfl⟩
  | 14 => ⟨7, of_decide_eq_true rfl⟩
  | 15 => ⟨8, of_decide_eq_true rfl⟩
  | 16 => ⟨5, of_decide_eq_true rfl⟩
  | 17 => ⟨7, of_decide_eq_true rfl⟩
  | 18 => ⟨6, of_decide_eq_true rfl⟩
  | 19 => ⟨8, of_decide_eq_true rfl⟩
  | 20 => ⟨7, of_decide_eq_true rfl⟩
  | 21 => ⟨8, of_decide_eq_true rfl⟩
  | 22 => ⟨3, of_decide_eq_true rfl⟩
  | 23 => ⟨4, of_decide_eq_true rfl⟩
  | 24 => ⟨5, of_decide_eq_true rfl⟩
  | 25 => ⟨6, of_decide_eq_true rfl⟩
  | 26 => ⟨7, of_decide_eq_true rfl⟩
  | 27 => ⟨8, of_decide_eq_true rfl⟩
  | 28 => ⟨4, of_decide_eq_true rfl⟩
  | 29 => ⟨7, of_decide_eq_true rfl⟩
  | 30 => ⟨8, of_decide_eq_true rfl⟩
  | 31 => ⟨5, of_decide_eq_true rfl⟩
  | 32 => ⟨6, of_decide_eq_true rfl⟩
  | 33 => ⟨7, of_decide_eq_true rfl⟩
  | 34 => ⟨8, of_decide_eq_true rfl⟩
  | 35 => ⟨8, of_decide_eq_true rfl⟩
  | 36 => ⟨7, of_decide_eq_true rfl⟩
  | 37 => ⟨8, of_decide_eq_true rfl⟩
  | 38 => ⟨8, of_decide_eq_true rfl⟩
  | 39 => ⟨4, of_decide_eq_true rfl⟩
  | 40 => ⟨5, of_decide_eq_true rfl⟩
  | 41 => ⟨6, of_decide_eq_true rfl⟩
  | 42 => ⟨7, of_decide_eq_true rfl⟩
  | 43 => ⟨8, of_decide_eq_true rfl⟩
  | 44 => ⟨5, of_decide_eq_true rfl⟩
  | 45 => ⟨6, of_decide_eq_true rfl⟩
  | 46 => ⟨6, of_decide_eq_true rfl⟩
  | 47 => ⟨7, of_decide_eq_true rfl⟩
  | 48 => ⟨8, of_decide_eq_true rfl⟩
  | 49 => ⟨7, of_decide_eq_true rfl⟩
  | 50 => ⟨8, of_decide_eq_true rfl⟩
  | 51 => ⟨5, of_decide_eq_true rfl⟩
  | 52 => ⟨6, of_decide_eq_true rfl⟩
  | 53 => ⟨7, of_decide_eq_true rfl⟩
  | 54 => ⟨8, of_decide_eq_true rfl⟩
  | 55 => ⟨7, of_decide_eq_true rfl⟩
  | 56 => ⟨8, of_decide_eq_true rfl⟩
  | 57 => ⟨7, of_decide_eq_true rfl⟩
  | 58 => ⟨8, of_decide_eq_true rfl⟩
  | 59 => ⟨8, of_decide_eq_true rfl⟩
  | 60 => ⟨6, of_decide_eq_true rfl⟩
  | 61 => ⟨7, of_decide_eq_true rfl⟩
  | 62 => ⟨8, of_decide_eq_true rfl⟩
  | 63 => ⟨7, of_decide_eq_true rfl⟩
  | 64 => ⟨7, of_decide_eq_true rfl⟩
  | 65 => ⟨8, of_decide_eq_true rfl⟩
  | 66 => ⟨8, of_decide_eq_true rfl⟩
  | _ => ⟨8, of_decide_eq_true rfl⟩
def triPts (x y : ℝ) (t : Fin 68) : E × E × E := (pt x y (triA t), pt x y (triB t), pt x y (triC t))


def pX (k : Fin 9) : Poly := match k.1 with
  | 0 => []
  | 1 => [[64375, 286000, 469725, 337700, 89600], [126875, 564125, 927225, 667075, 177100], [62500, 278125, 457500, 329375, 87500]]
  | 2 => [[64375, 286000, 469725, 337700, 89600], [126875, 564125, 927225, 667075, 177100], [62500, 278125, 457500, 329375, 87500]]
  | 3 => [[0, 12875, 44325, 49620, 17920], [0, 25375, 87450, 97995, 35420], [0, 12500, 43125, 48375, 17500]]
  | 4 => []
  | 5 => [[61800, 261685, 406611, 274572, 68096], [124375, 527625, 821475, 555905, 138180], [62500, 265625, 414375, 281000, 70000]]
  | 6 => []
  | 7 => [[61800, 274560, 450936, 324192, 86016], [124375, 553000, 908925, 653900, 173600], [62500, 278125, 457500, 329375, 87500]]
  | _ => []
def pY (k : Fin 9) : Poly := match k.1 with
  | 0 => []
  | 1 => []
  | 2 => [[13750, 63250, 105225, 74450, 18725], [29375, 135125, 225225, 160075, 40600], [15625, 71875, 120000, 85625, 21875]]
  | 3 => [[64375, 286000, 469725, 337700, 89600], [126875, 564125, 927225, 667075, 177100], [62500, 278125, 457500, 329375, 87500]]
  | 4 => [[64375, 286000, 469725, 337700, 89600], [126875, 564125, 927225, 667075, 177100], [62500, 278125, 457500, 329375, 87500]]
  | 5 => []
  | 6 => [[46950, 226095, 398610, 304860, 85395], [93750, 450750, 793650, 606300, 169650], [46875, 225000, 395625, 301875, 84375]]
  | 7 => []
  | _ => [[33200, 162845, 293385, 230410, 66670], [64375, 315625, 568425, 446225, 129050], [31250, 153125, 275625, 216250, 62500]]
def detP (a b c : Fin 9) : Poly :=
  subP (times (subP (pX b) (pX a)) (subP (pY c) (pY a)))
    (times (subP (pY b) (pY a)) (subP (pX c) (pX a)))
theorem rSq_ok : Bi.eq (times gNumP (times rP rP)) (times qFacP gDenP) = true := by decide +kernel
theorem det_poly_ok : ∀ t : Fin 68,
    Bi.eq (detP (triA t) (triB t) (triC t)) (times qFacP (scalePoly (sgn t) (DPoly t))) = true := by decide +kernel


private lemma r_eq_val (x y : ℝ) : val x y rP = rAX x y := rfl
private lemma gNum_eq_val (x y : ℝ) : val x y gNumP = gNumAX := by simp [gNumP, gNumAX, val, atR]
private lemma gDen_eq_val (x y : ℝ) : val x y gDenP = gDenAX x y := rfl
private def pXExpr (k : Fin 9) : Poly := match k.1 with
  | 0 => []
  | 1 => rP
  | 2 => rP
  | 3 => vRP
  | 4 => []
  | 5 => subP (subP sxRP rP) vRP
  | 6 => []
  | 7 => subP sxRP rP
  | _ => []
private def pYExpr (k : Fin 9) : Poly := match k.1 with
  | 0 => []
  | 1 => []
  | 2 => uRP
  | 3 => rP
  | 4 => rP
  | 5 => []
  | 6 => subP syRP rP
  | 7 => []
  | _ => subP (subP syRP rP) uRP
private theorem pX_ok : ∀ k : Fin 9, Bi.eq (pX k) (pXExpr k) = true := by decide +kernel
private theorem pY_ok : ∀ k : Fin 9, Bi.eq (pY k) (pYExpr k) = true := by decide +kernel
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
private lemma pt_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : Fin 9) :
    pt x y k = xy (val x y (pX k) / rAX x y) (val x y (pY k) / rAX x y) := by
  have hr := (rAX_pos hx hy).ne'
  have hpx := Bi.verified _ _ (pX_ok k) x y
  have hpy := Bi.verified _ _ (pY_ok k) x y
  have hval_nil : val x y [] = 0 := rfl
  have hr' : val x y rP ≠ 0 := hr
  rw [hpx, hpy]
  fin_cases k
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAX_eq_div hx hy])
    all_goals (try rw [syAX_eq_div hx hy])
    all_goals (try unfold uAX)
    all_goals (try unfold vAX)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAX, uRAX, vRAX, sxRAX, syRAX, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAX_eq_div hx hy])
    all_goals (try rw [syAX_eq_div hx hy])
    all_goals (try unfold uAX)
    all_goals (try unfold vAX)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAX, uRAX, vRAX, sxRAX, syRAX, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAX_eq_div hx hy])
    all_goals (try rw [syAX_eq_div hx hy])
    all_goals (try unfold uAX)
    all_goals (try unfold vAX)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAX, uRAX, vRAX, sxRAX, syRAX, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAX_eq_div hx hy])
    all_goals (try rw [syAX_eq_div hx hy])
    all_goals (try unfold uAX)
    all_goals (try unfold vAX)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAX, uRAX, vRAX, sxRAX, syRAX, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAX_eq_div hx hy])
    all_goals (try rw [syAX_eq_div hx hy])
    all_goals (try unfold uAX)
    all_goals (try unfold vAX)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAX, uRAX, vRAX, sxRAX, syRAX, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAX_eq_div hx hy])
    all_goals (try rw [syAX_eq_div hx hy])
    all_goals (try unfold uAX)
    all_goals (try unfold vAX)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAX, uRAX, vRAX, sxRAX, syRAX, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAX_eq_div hx hy])
    all_goals (try rw [syAX_eq_div hx hy])
    all_goals (try unfold uAX)
    all_goals (try unfold vAX)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAX, uRAX, vRAX, sxRAX, syRAX, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAX_eq_div hx hy])
    all_goals (try rw [syAX_eq_div hx hy])
    all_goals (try unfold uAX)
    all_goals (try unfold vAX)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAX, uRAX, vRAX, sxRAX, syRAX, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAX_eq_div hx hy])
    all_goals (try rw [syAX_eq_div hx hy])
    all_goals (try unfold uAX)
    all_goals (try unfold vAX)
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAX, uRAX, vRAX, sxRAX, syRAX, Int.cast_ofNat]; try field_simp [hr']; try ring)

private lemma det_tri {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : Fin 68) :
    det (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 =
      gScaleAX x y * ((sgn t : ℝ) * val x y (DPoly t)) := by
  have h1 := Bi.verified _ _ (det_poly_ok t) x y
  have h2 := Bi.verified _ _ rSq_ok x y
  simp only [detP, times_apply, val_subP, val_scalePoly] at h1
  simp only [times_apply, gNum_eq_val, r_eq_val, gDen_eq_val] at h2
  have hr := (rAX_pos hx hy).ne'
  have hg := (gDenAX_pos hx hy).ne'
  dsimp only [triPts]
  rw [pt_eq hx hy, pt_eq hx hy, pt_eq hx hy, det_xy_div hr, gScaleAX]
  field_simp [hr, hg]
  rw [h1]; linear_combination -((sgn t : ℝ) * val x y (DPoly t)) * h2

private lemma D_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : Fin 68) : val x y (DPoly t) ≠ 0 :=
  (val_pos_of_anyPos hx hy (DPoly t) (D_nn t) (D_pos_b t)).ne'
private lemma sgn_pm (t : Fin 68) : sgn t = 1 ∨ sgn t = -1 := by revert t; decide +kernel

def triIdx (t : Fin 68) : Fin 9 × Fin 9 × Fin 9 := (triA t, triB t, triC t)

def xIdx (r : Fin 20) : Fin 5 → Fin 9 := match r.1 with
  | 0 => ![0, 1, 3, 5, 6]
  | 1 => ![0, 2, 4, 7, 8]
  | 2 => ![0, 2, 4, 7, 8]
  | 3 => ![0, 1, 3, 5, 6]
  | 4 => ![0, 1, 3, 5, 6]
  | 5 => ![0, 2, 4, 7, 8]
  | 6 => ![0, 1, 3, 5, 6]
  | 7 => ![0, 1, 3, 5, 6]
  | 8 => ![0, 1, 3, 5, 6]
  | 9 => ![0, 1, 3, 5, 6]
  | 10 => ![0, 2, 4, 7, 8]
  | 11 => ![0, 2, 4, 7, 8]
  | 12 => ![0, 1, 3, 5, 6]
  | 13 => ![0, 1, 3, 5, 6]
  | 14 => ![0, 1, 3, 5, 6]
  | 15 => ![0, 2, 4, 7, 8]
  | 16 => ![0, 2, 4, 7, 8]
  | 17 => ![0, 1, 3, 5, 6]
  | 18 => ![0, 1, 3, 5, 6]
  | _ => ![0, 2, 4, 7, 8]
def yIdx (r : Fin 20) : Fin 5 → Fin 9 := match r.1 with
  | 0 => ![1, 3, 0, 6, 5]
  | 1 => ![8, 4, 7, 2, 0]
  | 2 => ![4, 8, 7, 2, 0]
  | 3 => ![3, 6, 1, 0, 5]
  | 4 => ![5, 3, 6, 1, 0]
  | 5 => ![4, 8, 2, 0, 7]
  | 6 => ![1, 6, 5, 3, 0]
  | 7 => ![1, 0, 5, 6, 3]
  | 8 => ![1, 5, 6, 3, 0]
  | 9 => ![1, 6, 5, 0, 3]
  | 10 => ![2, 8, 7, 4, 0]
  | 11 => ![7, 4, 8, 2, 0]
  | 12 => ![5, 3, 6, 0, 1]
  | 13 => ![5, 3, 1, 6, 0]
  | 14 => ![1, 3, 5, 6, 0]
  | 15 => ![2, 4, 7, 8, 0]
  | 16 => ![7, 4, 2, 8, 0]
  | 17 => ![1, 3, 6, 0, 5]
  | 18 => ![5, 6, 1, 3, 0]
  | _ => ![7, 8, 2, 4, 0]
def zIdx (r : Fin 20) : Fin 5 → Fin 9 := match r.1 with
  | 0 => ![0, 2, 4, 7, 8]
  | 1 => ![0, 1, 3, 5, 6]
  | 2 => ![0, 1, 3, 5, 6]
  | 3 => ![0, 2, 4, 7, 8]
  | 4 => ![0, 2, 4, 7, 8]
  | 5 => ![0, 1, 3, 5, 6]
  | 6 => ![0, 2, 4, 7, 8]
  | 7 => ![0, 2, 4, 7, 8]
  | 8 => ![0, 2, 4, 7, 8]
  | 9 => ![0, 2, 4, 7, 8]
  | 10 => ![0, 1, 3, 5, 6]
  | 11 => ![0, 1, 3, 5, 6]
  | 12 => ![0, 2, 4, 7, 8]
  | 13 => ![0, 2, 4, 7, 8]
  | 14 => ![0, 2, 4, 7, 8]
  | 15 => ![0, 1, 3, 5, 6]
  | 16 => ![0, 1, 3, 5, 6]
  | 17 => ![0, 2, 4, 7, 8]
  | 18 => ![0, 2, 4, 7, 8]
  | _ => ![0, 1, 3, 5, 6]
def Xblk (x y : ℝ) (r : Fin 20) (i : Fin 5) : E := pt x y (xIdx r i)
def Yblk (x y : ℝ) (r : Fin 20) (i : Fin 5) : E := pt x y (yIdx r i)
def Zblk (x y : ℝ) (r : Fin 20) (i : Fin 5) : E := pt x y (zIdx r i)

def baseCol0 : Fin 5 → Fin 9 := ![⟨0, of_decide_eq_true rfl⟩, ⟨1, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
def baseCol1 : Fin 5 → Fin 9 := ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩, ⟨8, of_decide_eq_true rfl⟩]


private def base (c : Fin 5 → Fin 9) : Fin 5 → Fin 9 :=
  if ∃ i, c i = 1 then baseCol0 else baseCol1

private def pos (c : Fin 5 → Fin 9) (i : Fin 5) : Fin 5 :=
  ![0,1,1,2,2,3,4,3,4] (c i)

private def GoodCol (c : Fin 5 → Fin 9) : Prop :=
  (∀ i j, pos c i = pos c j → i = j) ∧ ∀ i, c i = base c (pos c i)

private instance (c : Fin 5 → Fin 9) : Decidable (GoodCol c) := by
  unfold GoodCol
  infer_instance

private lemma good_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {c : Fin 5 → Fin 9} (hc : GoodCol c) :
    (fun i => pt x y (c i)) ∈ Slice5 (uAX x y) (vAX x y) := by
  have hb := AX_valid (uAX_pos hx hy) (uAX_lt_one hx hy) (vAX_pos hx hy)
    (vAX_lt_uAX hx hy) (sx_le_two_AX hx hy)
  refine slice5_of_perm (pt x y) (base c) c ?_ (pos c) hc.1 hc.2
  unfold base
  split
  · convert hb.1 using 1
    ext i
    fin_cases i <;> rfl
  · convert hb.2 using 1
    ext i
    fin_cases i <;> rfl

private theorem Xblk_ok : ∀ r : Fin 20, GoodCol (xIdx r) := by decide +kernel
private lemma Xblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 20) :
    Xblk x y r ∈ Slice5 (uAX x y) (vAX x y) := good_mem hx hy (Xblk_ok r)

private theorem Yblk_ok : ∀ r : Fin 20, GoodCol (yIdx r) := by decide +kernel
private lemma Yblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 20) :
    Yblk x y r ∈ Slice5 (uAX x y) (vAX x y) := good_mem hx hy (Yblk_ok r)

private theorem Zblk_ok : ∀ r : Fin 20, GoodCol (zIdx r) := by decide +kernel
private lemma Zblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 20) :
    Zblk x y r ∈ Slice5 (uAX x y) (vAX x y) := good_mem hx hy (Zblk_ok r)

private lemma det_tri_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : Fin 68) :
    det (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 ≠ 0 := by
  rw [det_tri hx hy t]
  have hg := (gScaleAX_pos hx hy).ne'
  have hs : (sgn t : ℝ) ≠ 0 := by rcases sgn_pm t with h | h <;> simp [h]
  exact mul_ne_zero hg (mul_ne_zero hs (D_ne hx hy t))

private theorem slot_perm_ok : ∀ (r : Fin 20) (i j : Fin 5), (match slot r i j with | none => true | some t => isPerm3 (triIdx t) (xIdx r i, yIdx r i, zIdx r j)) = true := by decide +kernel

private lemma det_slot_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 20) (i j : Fin 5) (t : Fin 68)
    (hs : slot r i j = some t) : det (Xblk x y r i) (Yblk x y r i) (Zblk x y r j) ≠ 0 := by
  have hp := slot_perm_ok r i j; rw [hs] at hp
  exact det_ne_of_isPerm3 (pt x y) hp (det_tri_ne hx hy t)

private lemma circ_slot_eq {x y : ℝ} (r : Fin 20) (i j : Fin 5) (t : Fin 68)
    (hs : slot r i j = some t) (F : E → E → ℝ) (hF : PathLaw F) :
    circulation F (Xblk x y r i) (Yblk x y r i) (Zblk x y r j) /
      det (Xblk x y r i) (Yblk x y r i) (Zblk x y r j) =
    circulation F (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 /
      det (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 := by
  have hp := slot_perm_ok r i j; rw [hs] at hp
  exact circ_div_det_of_isPerm3 (pt x y) hp F hF

def edgeArr (e : Fin 30) : Fin 9 × Fin 9 := match e.1 with
  | 0 => (⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩)
  | 1 => (⟨0, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩)
  | 2 => (⟨0, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 3 => (⟨0, of_decide_eq_true rfl⟩, ⟨8, of_decide_eq_true rfl⟩)
  | 4 => (⟨1, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩)
  | 5 => (⟨1, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩)
  | 6 => (⟨1, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩)
  | 7 => (⟨1, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 8 => (⟨1, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 9 => (⟨1, of_decide_eq_true rfl⟩, ⟨8, of_decide_eq_true rfl⟩)
  | 10 => (⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩)
  | 11 => (⟨2, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩)
  | 12 => (⟨2, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 13 => (⟨2, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 14 => (⟨2, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 15 => (⟨2, of_decide_eq_true rfl⟩, ⟨8, of_decide_eq_true rfl⟩)
  | 16 => (⟨3, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩)
  | 17 => (⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 18 => (⟨3, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 19 => (⟨3, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 20 => (⟨3, of_decide_eq_true rfl⟩, ⟨8, of_decide_eq_true rfl⟩)
  | 21 => (⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 22 => (⟨4, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 23 => (⟨4, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 24 => (⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 25 => (⟨5, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 26 => (⟨5, of_decide_eq_true rfl⟩, ⟨8, of_decide_eq_true rfl⟩)
  | 27 => (⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 28 => (⟨6, of_decide_eq_true rfl⟩, ⟨8, of_decide_eq_true rfl⟩)
  | _ => (⟨7, of_decide_eq_true rfl⟩, ⟨8, of_decide_eq_true rfl⟩)

def usedPair (u v : Fin 9) : Bool := match u.1, v.1 with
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
  | 0, 8 => true
  | 8, 0 => true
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
  | 1, 8 => true
  | 8, 1 => true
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
  | 2, 8 => true
  | 8, 2 => true
  | 3, 4 => true
  | 4, 3 => true
  | 3, 5 => true
  | 5, 3 => true
  | 3, 6 => true
  | 6, 3 => true
  | 3, 7 => true
  | 7, 3 => true
  | 3, 8 => true
  | 8, 3 => true
  | 4, 5 => true
  | 5, 4 => true
  | 4, 6 => true
  | 6, 4 => true
  | 4, 7 => true
  | 7, 4 => true
  | 4, 8 => true
  | 8, 4 => true
  | 5, 6 => true
  | 6, 5 => true
  | 5, 7 => true
  | 7, 5 => true
  | 5, 8 => true
  | 8, 5 => true
  | 6, 7 => true
  | 7, 6 => true
  | 6, 8 => true
  | 8, 6 => true
  | 7, 8 => true
  | 8, 7 => true
  | _, _ => false

def directEdge (u v : Fin 9) : Option (Fin 30) := match u.1, v.1 with
  | 0, 2 => some ⟨0, of_decide_eq_true rfl⟩
  | 0, 3 => some ⟨1, of_decide_eq_true rfl⟩
  | 0, 5 => some ⟨2, of_decide_eq_true rfl⟩
  | 0, 8 => some ⟨3, of_decide_eq_true rfl⟩
  | 1, 2 => some ⟨4, of_decide_eq_true rfl⟩
  | 1, 3 => some ⟨5, of_decide_eq_true rfl⟩
  | 1, 4 => some ⟨6, of_decide_eq_true rfl⟩
  | 1, 6 => some ⟨7, of_decide_eq_true rfl⟩
  | 1, 7 => some ⟨8, of_decide_eq_true rfl⟩
  | 1, 8 => some ⟨9, of_decide_eq_true rfl⟩
  | 2, 3 => some ⟨10, of_decide_eq_true rfl⟩
  | 2, 4 => some ⟨11, of_decide_eq_true rfl⟩
  | 2, 5 => some ⟨12, of_decide_eq_true rfl⟩
  | 2, 6 => some ⟨13, of_decide_eq_true rfl⟩
  | 2, 7 => some ⟨14, of_decide_eq_true rfl⟩
  | 2, 8 => some ⟨15, of_decide_eq_true rfl⟩
  | 3, 4 => some ⟨16, of_decide_eq_true rfl⟩
  | 3, 5 => some ⟨17, of_decide_eq_true rfl⟩
  | 3, 6 => some ⟨18, of_decide_eq_true rfl⟩
  | 3, 7 => some ⟨19, of_decide_eq_true rfl⟩
  | 3, 8 => some ⟨20, of_decide_eq_true rfl⟩
  | 4, 5 => some ⟨21, of_decide_eq_true rfl⟩
  | 4, 6 => some ⟨22, of_decide_eq_true rfl⟩
  | 4, 7 => some ⟨23, of_decide_eq_true rfl⟩
  | 5, 6 => some ⟨24, of_decide_eq_true rfl⟩
  | 5, 7 => some ⟨25, of_decide_eq_true rfl⟩
  | 5, 8 => some ⟨26, of_decide_eq_true rfl⟩
  | 6, 7 => some ⟨27, of_decide_eq_true rfl⟩
  | 6, 8 => some ⟨28, of_decide_eq_true rfl⟩
  | 7, 8 => some ⟨29, of_decide_eq_true rfl⟩
  | _, _ => none

def segInc (u v : Fin 9) (e : Fin 30) : ℤ :=
  match directEdge u v with
  | some e0 => if e = e0 then 1 else 0
  | none => match directEdge v u with
    | some e0 => if e = e0 then -1 else 0
    | none => match u.1, v.1 with
      | 0, 1 => (if e.1 = 2 then 1 else 0) + (if e.1 = 25 then 1 else 0) + (if e.1 = 8 then -1 else 0)
      | 1, 0 => (if e.1 = 2 then -1 else 0) + (if e.1 = 25 then -1 else 0) + (if e.1 = 8 then 1 else 0)
      | 0, 4 => (if e.1 = 3 then 1 else 0) + (if e.1 = 28 then -1 else 0) + (if e.1 = 22 then -1 else 0)
      | 4, 0 => (if e.1 = 3 then -1 else 0) + (if e.1 = 28 then 1 else 0) + (if e.1 = 22 then 1 else 0)
      | 0, 6 => (if e.1 = 3 then 1 else 0) + (if e.1 = 28 then -1 else 0)
      | 6, 0 => (if e.1 = 3 then -1 else 0) + (if e.1 = 28 then 1 else 0)
      | 0, 7 => (if e.1 = 2 then 1 else 0) + (if e.1 = 25 then 1 else 0)
      | 7, 0 => (if e.1 = 2 then -1 else 0) + (if e.1 = 25 then -1 else 0)
      | 1, 5 => (if e.1 = 8 then 1 else 0) + (if e.1 = 25 then -1 else 0)
      | 5, 1 => (if e.1 = 8 then -1 else 0) + (if e.1 = 25 then 1 else 0)
      | 4, 8 => (if e.1 = 22 then 1 else 0) + (if e.1 = 28 then 1 else 0)
      | 8, 4 => (if e.1 = 22 then -1 else 0) + (if e.1 = 28 then -1 else 0)
      | _, _ => 0

def edgeTerms (e : Fin 30) : List (Fin 68 × ℤ) := match e.1 with
  | 0 => [(⟨0, of_decide_eq_true rfl⟩, -1), (⟨5, of_decide_eq_true rfl⟩, 1), (⟨6, of_decide_eq_true rfl⟩, 1), (⟨7, of_decide_eq_true rfl⟩, -1), (⟨8, of_decide_eq_true rfl⟩, 1), (⟨9, of_decide_eq_true rfl⟩, -1), (⟨10, of_decide_eq_true rfl⟩, 1)]
  | 1 => [(⟨1, of_decide_eq_true rfl⟩, -1), (⟨5, of_decide_eq_true rfl⟩, -1), (⟨11, of_decide_eq_true rfl⟩, 1), (⟨12, of_decide_eq_true rfl⟩, -1), (⟨13, of_decide_eq_true rfl⟩, 1), (⟨14, of_decide_eq_true rfl⟩, -1), (⟨15, of_decide_eq_true rfl⟩, 1)]
  | 2 => [(⟨0, of_decide_eq_true rfl⟩, 1), (⟨1, of_decide_eq_true rfl⟩, 1), (⟨2, of_decide_eq_true rfl⟩, 1), (⟨3, of_decide_eq_true rfl⟩, 1), (⟨4, of_decide_eq_true rfl⟩, 1), (⟨7, of_decide_eq_true rfl⟩, 1), (⟨9, of_decide_eq_true rfl⟩, 1), (⟨12, of_decide_eq_true rfl⟩, 1), (⟨14, of_decide_eq_true rfl⟩, 1), (⟨16, of_decide_eq_true rfl⟩, 1), (⟨17, of_decide_eq_true rfl⟩, 1), (⟨18, of_decide_eq_true rfl⟩, 1), (⟨19, of_decide_eq_true rfl⟩, 1), (⟨20, of_decide_eq_true rfl⟩, 1), (⟨21, of_decide_eq_true rfl⟩, 1)]
  | 3 => [(⟨2, of_decide_eq_true rfl⟩, -1), (⟨3, of_decide_eq_true rfl⟩, -1), (⟨4, of_decide_eq_true rfl⟩, -1), (⟨6, of_decide_eq_true rfl⟩, -1), (⟨8, of_decide_eq_true rfl⟩, -1), (⟨10, of_decide_eq_true rfl⟩, -1), (⟨11, of_decide_eq_true rfl⟩, -1), (⟨13, of_decide_eq_true rfl⟩, -1), (⟨15, of_decide_eq_true rfl⟩, -1), (⟨16, of_decide_eq_true rfl⟩, -1), (⟨17, of_decide_eq_true rfl⟩, -1), (⟨18, of_decide_eq_true rfl⟩, -1), (⟨19, of_decide_eq_true rfl⟩, -1), (⟨20, of_decide_eq_true rfl⟩, -1), (⟨21, of_decide_eq_true rfl⟩, -1)]
  | 4 => [(⟨0, of_decide_eq_true rfl⟩, 1), (⟨22, of_decide_eq_true rfl⟩, 1), (⟨23, of_decide_eq_true rfl⟩, 1), (⟨24, of_decide_eq_true rfl⟩, 1), (⟨25, of_decide_eq_true rfl⟩, 1), (⟨26, of_decide_eq_true rfl⟩, 1), (⟨27, of_decide_eq_true rfl⟩, 1)]
  | 5 => [(⟨1, of_decide_eq_true rfl⟩, 1), (⟨22, of_decide_eq_true rfl⟩, -1), (⟨28, of_decide_eq_true rfl⟩, 1), (⟨29, of_decide_eq_true rfl⟩, 1), (⟨30, of_decide_eq_true rfl⟩, 1)]
  | 6 => [(⟨2, of_decide_eq_true rfl⟩, 1), (⟨23, of_decide_eq_true rfl⟩, -1), (⟨28, of_decide_eq_true rfl⟩, -1), (⟨31, of_decide_eq_true rfl⟩, 1), (⟨32, of_decide_eq_true rfl⟩, 1), (⟨33, of_decide_eq_true rfl⟩, 1), (⟨34, of_decide_eq_true rfl⟩, 1)]
  | 7 => [(⟨3, of_decide_eq_true rfl⟩, 1), (⟨25, of_decide_eq_true rfl⟩, -1), (⟨32, of_decide_eq_true rfl⟩, -1), (⟨36, of_decide_eq_true rfl⟩, 1), (⟨37, of_decide_eq_true rfl⟩, 1)]
  | 8 => [(⟨0, of_decide_eq_true rfl⟩, -1), (⟨1, of_decide_eq_true rfl⟩, -1), (⟨2, of_decide_eq_true rfl⟩, -1), (⟨3, of_decide_eq_true rfl⟩, -1), (⟨4, of_decide_eq_true rfl⟩, -1), (⟨24, of_decide_eq_true rfl⟩, -1), (⟨26, of_decide_eq_true rfl⟩, -1), (⟨29, of_decide_eq_true rfl⟩, -1), (⟨31, of_decide_eq_true rfl⟩, -1), (⟨33, of_decide_eq_true rfl⟩, -1), (⟨35, of_decide_eq_true rfl⟩, -1), (⟨36, of_decide_eq_true rfl⟩, -1), (⟨38, of_decide_eq_true rfl⟩, -1)]
  | 9 => [(⟨4, of_decide_eq_true rfl⟩, 1), (⟨27, of_decide_eq_true rfl⟩, -1), (⟨30, of_decide_eq_true rfl⟩, -1), (⟨34, of_decide_eq_true rfl⟩, -1), (⟨35, of_decide_eq_true rfl⟩, 1), (⟨37, of_decide_eq_true rfl⟩, -1), (⟨38, of_decide_eq_true rfl⟩, 1)]
  | 10 => [(⟨5, of_decide_eq_true rfl⟩, 1), (⟨22, of_decide_eq_true rfl⟩, 1), (⟨39, of_decide_eq_true rfl⟩, 1), (⟨40, of_decide_eq_true rfl⟩, 1), (⟨41, of_decide_eq_true rfl⟩, 1), (⟨42, of_decide_eq_true rfl⟩, 1), (⟨43, of_decide_eq_true rfl⟩, 1)]
  | 11 => [(⟨6, of_decide_eq_true rfl⟩, 1), (⟨23, of_decide_eq_true rfl⟩, 1), (⟨39, of_decide_eq_true rfl⟩, -1), (⟨44, of_decide_eq_true rfl⟩, 1), (⟨45, of_decide_eq_true rfl⟩, 1)]
  | 12 => [(⟨7, of_decide_eq_true rfl⟩, -1), (⟨24, of_decide_eq_true rfl⟩, 1), (⟨40, of_decide_eq_true rfl⟩, -1), (⟨44, of_decide_eq_true rfl⟩, -1), (⟨46, of_decide_eq_true rfl⟩, -1), (⟨47, of_decide_eq_true rfl⟩, 1), (⟨48, of_decide_eq_true rfl⟩, -1)]
  | 13 => [(⟨8, of_decide_eq_true rfl⟩, 1), (⟨25, of_decide_eq_true rfl⟩, 1), (⟨41, of_decide_eq_true rfl⟩, -1), (⟨45, of_decide_eq_true rfl⟩, -1), (⟨46, of_decide_eq_true rfl⟩, 1), (⟨49, of_decide_eq_true rfl⟩, 1), (⟨50, of_decide_eq_true rfl⟩, 1)]
  | 14 => [(⟨9, of_decide_eq_true rfl⟩, -1), (⟨26, of_decide_eq_true rfl⟩, 1), (⟨42, of_decide_eq_true rfl⟩, -1), (⟨47, of_decide_eq_true rfl⟩, -1), (⟨49, of_decide_eq_true rfl⟩, -1)]
  | 15 => [(⟨10, of_decide_eq_true rfl⟩, 1), (⟨27, of_decide_eq_true rfl⟩, 1), (⟨43, of_decide_eq_true rfl⟩, -1), (⟨48, of_decide_eq_true rfl⟩, 1), (⟨50, of_decide_eq_true rfl⟩, -1)]
  | 16 => [(⟨11, of_decide_eq_true rfl⟩, 1), (⟨28, of_decide_eq_true rfl⟩, 1), (⟨39, of_decide_eq_true rfl⟩, 1), (⟨51, of_decide_eq_true rfl⟩, 1), (⟨52, of_decide_eq_true rfl⟩, 1), (⟨53, of_decide_eq_true rfl⟩, 1), (⟨54, of_decide_eq_true rfl⟩, 1)]
  | 17 => [(⟨12, of_decide_eq_true rfl⟩, -1), (⟨40, of_decide_eq_true rfl⟩, 1), (⟨51, of_decide_eq_true rfl⟩, -1), (⟨55, of_decide_eq_true rfl⟩, 1), (⟨56, of_decide_eq_true rfl⟩, -1)]
  | 18 => [(⟨13, of_decide_eq_true rfl⟩, 1), (⟨41, of_decide_eq_true rfl⟩, 1), (⟨52, of_decide_eq_true rfl⟩, -1), (⟨57, of_decide_eq_true rfl⟩, 1), (⟨58, of_decide_eq_true rfl⟩, 1)]
  | 19 => [(⟨14, of_decide_eq_true rfl⟩, -1), (⟨29, of_decide_eq_true rfl⟩, 1), (⟨42, of_decide_eq_true rfl⟩, 1), (⟨53, of_decide_eq_true rfl⟩, -1), (⟨55, of_decide_eq_true rfl⟩, -1), (⟨57, of_decide_eq_true rfl⟩, -1), (⟨59, of_decide_eq_true rfl⟩, -1)]
  | 20 => [(⟨15, of_decide_eq_true rfl⟩, 1), (⟨30, of_decide_eq_true rfl⟩, 1), (⟨43, of_decide_eq_true rfl⟩, 1), (⟨54, of_decide_eq_true rfl⟩, -1), (⟨56, of_decide_eq_true rfl⟩, 1), (⟨58, of_decide_eq_true rfl⟩, -1), (⟨59, of_decide_eq_true rfl⟩, 1)]
  | 21 => [(⟨16, of_decide_eq_true rfl⟩, -1), (⟨31, of_decide_eq_true rfl⟩, 1), (⟨44, of_decide_eq_true rfl⟩, 1), (⟨51, of_decide_eq_true rfl⟩, 1), (⟨60, of_decide_eq_true rfl⟩, -1), (⟨61, of_decide_eq_true rfl⟩, 1), (⟨62, of_decide_eq_true rfl⟩, -1)]
  | 22 => [(⟨2, of_decide_eq_true rfl⟩, 1), (⟨6, of_decide_eq_true rfl⟩, 1), (⟨11, of_decide_eq_true rfl⟩, 1), (⟨16, of_decide_eq_true rfl⟩, 1), (⟨17, of_decide_eq_true rfl⟩, 1), (⟨32, of_decide_eq_true rfl⟩, 1), (⟨34, of_decide_eq_true rfl⟩, 1), (⟨45, of_decide_eq_true rfl⟩, 1), (⟨52, of_decide_eq_true rfl⟩, 1), (⟨54, of_decide_eq_true rfl⟩, 1), (⟨60, of_decide_eq_true rfl⟩, 1), (⟨62, of_decide_eq_true rfl⟩, 1), (⟨63, of_decide_eq_true rfl⟩, 1)]
  | 23 => [(⟨17, of_decide_eq_true rfl⟩, -1), (⟨33, of_decide_eq_true rfl⟩, 1), (⟨53, of_decide_eq_true rfl⟩, 1), (⟨61, of_decide_eq_true rfl⟩, -1), (⟨63, of_decide_eq_true rfl⟩, -1)]
  | 24 => [(⟨18, of_decide_eq_true rfl⟩, 1), (⟨46, of_decide_eq_true rfl⟩, -1), (⟨60, of_decide_eq_true rfl⟩, -1), (⟨64, of_decide_eq_true rfl⟩, -1), (⟨65, of_decide_eq_true rfl⟩, 1)]
  | 25 => [(⟨0, of_decide_eq_true rfl⟩, 1), (⟨1, of_decide_eq_true rfl⟩, 1), (⟨2, of_decide_eq_true rfl⟩, 1), (⟨3, of_decide_eq_true rfl⟩, 1), (⟨4, of_decide_eq_true rfl⟩, 1), (⟨9, of_decide_eq_true rfl⟩, 1), (⟨14, of_decide_eq_true rfl⟩, 1), (⟨17, of_decide_eq_true rfl⟩, 1), (⟨20, of_decide_eq_true rfl⟩, 1), (⟨21, of_decide_eq_true rfl⟩, 1), (⟨24, of_decide_eq_true rfl⟩, 1), (⟨31, of_decide_eq_true rfl⟩, 1), (⟨35, of_decide_eq_true rfl⟩, 1), (⟨47, of_decide_eq_true rfl⟩, 1), (⟨55, of_decide_eq_true rfl⟩, 1), (⟨61, of_decide_eq_true rfl⟩, 1), (⟨64, of_decide_eq_true rfl⟩, 1), (⟨66, of_decide_eq_true rfl⟩, 1)]
  | 26 => [(⟨19, of_decide_eq_true rfl⟩, 1), (⟨35, of_decide_eq_true rfl⟩, -1), (⟨48, of_decide_eq_true rfl⟩, -1), (⟨56, of_decide_eq_true rfl⟩, -1), (⟨62, of_decide_eq_true rfl⟩, -1), (⟨65, of_decide_eq_true rfl⟩, -1), (⟨66, of_decide_eq_true rfl⟩, -1)]
  | 27 => [(⟨20, of_decide_eq_true rfl⟩, -1), (⟨36, of_decide_eq_true rfl⟩, 1), (⟨49, of_decide_eq_true rfl⟩, 1), (⟨57, of_decide_eq_true rfl⟩, 1), (⟨63, of_decide_eq_true rfl⟩, 1), (⟨64, of_decide_eq_true rfl⟩, -1), (⟨67, of_decide_eq_true rfl⟩, -1)]
  | 28 => [(⟨2, of_decide_eq_true rfl⟩, 1), (⟨3, of_decide_eq_true rfl⟩, 1), (⟨6, of_decide_eq_true rfl⟩, 1), (⟨8, of_decide_eq_true rfl⟩, 1), (⟨11, of_decide_eq_true rfl⟩, 1), (⟨13, of_decide_eq_true rfl⟩, 1), (⟨16, of_decide_eq_true rfl⟩, 1), (⟨17, of_decide_eq_true rfl⟩, 1), (⟨18, of_decide_eq_true rfl⟩, 1), (⟨20, of_decide_eq_true rfl⟩, 1), (⟨34, of_decide_eq_true rfl⟩, 1), (⟨37, of_decide_eq_true rfl⟩, 1), (⟨50, of_decide_eq_true rfl⟩, 1), (⟨54, of_decide_eq_true rfl⟩, 1), (⟨58, of_decide_eq_true rfl⟩, 1), (⟨62, of_decide_eq_true rfl⟩, 1), (⟨65, of_decide_eq_true rfl⟩, 1), (⟨67, of_decide_eq_true rfl⟩, 1)]
  | _ => [(⟨21, of_decide_eq_true rfl⟩, 1), (⟨38, of_decide_eq_true rfl⟩, -1), (⟨59, of_decide_eq_true rfl⟩, -1), (⟨66, of_decide_eq_true rfl⟩, 1), (⟨67, of_decide_eq_true rfl⟩, -1)]

def bDir (e : Fin 30) : ℤ := match e.1 with
  | 2 => 5
  | 3 => -5
  | 4 => 5
  | 8 => -5
  | 10 => 5
  | 16 => 5
  | 22 => 5
  | 25 => 5
  | 28 => 5
  | _ => 0

def bdryList : List (Fin 30 × ℤ) := [(⟨2, of_decide_eq_true rfl⟩, 5), (⟨3, of_decide_eq_true rfl⟩, -5), (⟨4, of_decide_eq_true rfl⟩, 5), (⟨8, of_decide_eq_true rfl⟩, -5), (⟨10, of_decide_eq_true rfl⟩, 5), (⟨16, of_decide_eq_true rfl⟩, 5), (⟨22, of_decide_eq_true rfl⟩, 5), (⟨25, of_decide_eq_true rfl⟩, 5), (⟨28, of_decide_eq_true rfl⟩, 5)]

private theorem used_sym : ∀ u v : Fin 9, usedPair v u = usedPair u v := by decide +kernel
private theorem used_tri : ∀ t : Fin 68, usedPair (triIdx t).1 (triIdx t).2.1 = true ∧ usedPair (triIdx t).2.1 (triIdx t).2.2 = true ∧ usedPair (triIdx t).2.2 (triIdx t).1 = true := by decide +kernel
private theorem seg_diag : ∀ (u : Fin 9) (e : Fin 30), segInc u u e = 0 := by decide +kernel
private theorem seg_skew : ∀ (u v : Fin 9) (e : Fin 30), segInc v u e = -segInc u v e := by decide +kernel
private theorem direct_ok : ∀ (u v : Fin 9), (match directEdge u v with | none => true | some e0 => decide (edgeArr e0 = (u, v))) = true := by decide +kernel
private theorem tri_inc_ok : ∀ (t : Fin 68) (e : Fin 30), listWeight (edgeTerms e) t = sgn t * (segInc (triIdx t).1 (triIdx t).2.1 e + segInc (triIdx t).2.1 (triIdx t).2.2 e + segInc (triIdx t).2.2 (triIdx t).1 e) := by decide +kernel
private theorem bdry_list_ok : ∀ e : Fin 30, bDir e = listWeight bdryList e := by decide +kernel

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
private lemma edge_val_26 (x y : ℝ) :
    ((edgeTerms ⟨26, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨26, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_26 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_27 (x y : ℝ) :
    ((edgeTerms ⟨27, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨27, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_27 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_28 (x y : ℝ) :
    ((edgeTerms ⟨28, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨28, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_28 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_29 (x y : ℝ) :
    ((edgeTerms ⟨29, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum =
      (bDir ⟨29, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_29 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]

set_option linter.unusedSimpArgs false in
private lemma edge_balance {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (F : E → E → ℝ) (hF : PathLaw F) :
    ∑ t : Fin 68, (sgn t : ℝ) * val x y (CPoly t) *
        circulation F (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 =
      (5 : ℝ) * val x y WPoly * boundary F O (B 1) (C 1 (uAX x y)) (D 1 (vAX x y)) (E₀ 1) := by
  have hskew : ∀ a b, F b a = -F a b := fun a b => by linarith only [hF.1 a b]
  have hval_nil : val x y [] = 0 := rfl
  have hu := uAX_pos hx hy
  have hu1 := uAX_lt_one hx hy
  have hv_hi : vAX x y < 1 / 5 := by rw [v_strip hx hy]; exact (stripV_mem hy).2
  have hv := vAX_pos hx hy; have hvu := vAX_lt_uAX hx hy; have hv1 : vAX x y < 1 := hvu.trans hu1
  have hsx_le := sx_le_two_AX hx hy
  have hfx_pos := (fx_bounds hu hu1 hv hv1).1
  have hgy_pos := (gy_bounds hu hu1 hv hv1).1
  have hgy_lt := gy_lt_fx hu hu1 hv hvu
  have hsx_gt : 5 / 3 < sx (uAX x y) (vAX x y) := by unfold sx; linarith
  have hsy_gt := sy_gt_one_add_u hu hu1 hv hv1
  have hsy_le : sy (uAX x y) (vAX x y) ≤ 2 := by
    unfold sy
    unfold sx at hsx_le
    linarith only [hsx_le,hgy_lt]
  -- Index paths along the two coordinate sides are 0,5,7,1 and 0,8,6,4.
  have h057 := hF.2 (pt x y 0) (pt x y 7) (pt x y 5) (by dsimp only [pt, O]; apply seg_x <;> linarith)
  have h071 := hF.2 (pt x y 0) (pt x y 1) (pt x y 7) (by dsimp only [pt, O, B]; apply seg_x <;> linarith)
  have h571 := hF.2 (pt x y 5) (pt x y 1) (pt x y 7) (by dsimp only [pt, B]; apply seg_x <;> linarith)
  have h086 := hF.2 (pt x y 0) (pt x y 6) (pt x y 8) (by dsimp only [pt, O]; apply seg_y <;> linarith)
  have h064 := hF.2 (pt x y 0) (pt x y 4) (pt x y 6) (by dsimp only [pt, O, E₀]; apply seg_y <;> linarith)
  have h864 := hF.2 (pt x y 8) (pt x y 4) (pt x y 6) (by dsimp only [pt, E₀]; apply seg_y <;> linarith)
  let edgeF : Fin 30 → ℝ := fun e => F (pt x y (edgeArr e).1) (pt x y (edgeArr e).2)
  have hseg : ∀ u v : Fin 9, usedPair u v = true → F (pt x y u) (pt x y v) = ∑ e : Fin 30, (segInc u v e : ℝ) * edgeF e := by
    refine hseg_of_sym (pt x y) edgeF segInc usedPair F hF used_sym seg_diag seg_skew fun u v huv hused => ?_
    cases hd : directEdge u v with
    | some e0 =>
      have hde := direct_ok u v; rw [hd] at hde
      have he_eq : edgeArr e0 = (u, v) := of_decide_eq_true hde
      rw [sum_single_edge edgeF e0 (segInc u v) (fun e => by simp [segInc, hd])]
      dsimp only [edgeF]; rw [he_eq]
    | none =>
      have hcases : (u = ⟨0, of_decide_eq_true rfl⟩ ∧ v = ⟨1, of_decide_eq_true rfl⟩) ∨ (u = ⟨0, of_decide_eq_true rfl⟩ ∧ v = ⟨4, of_decide_eq_true rfl⟩) ∨ (u = ⟨0, of_decide_eq_true rfl⟩ ∧ v = ⟨6, of_decide_eq_true rfl⟩) ∨ (u = ⟨0, of_decide_eq_true rfl⟩ ∧ v = ⟨7, of_decide_eq_true rfl⟩) ∨ (u = ⟨1, of_decide_eq_true rfl⟩ ∧ v = ⟨5, of_decide_eq_true rfl⟩) ∨ (u = ⟨4, of_decide_eq_true rfl⟩ ∧ v = ⟨8, of_decide_eq_true rfl⟩) := by
        revert huv hused hd
        fin_cases u <;> fin_cases v <;> decide +kernel
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [sum_eq_list_sum edgeF (segInc ⟨0, of_decide_eq_true rfl⟩ ⟨1, of_decide_eq_true rfl⟩) [(⟨2, of_decide_eq_true rfl⟩, 1), (⟨25, of_decide_eq_true rfl⟩, 1), (⟨8, of_decide_eq_true rfl⟩, -1)] (by decide +kernel)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeF, edgeArr, add_zero, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
        have s1 := hskew (pt x y 1) (pt x y 7); dsimp only [pt] at h071 h057 s1 ⊢; linarith only [h071, h057, s1]
      · rw [sum_eq_list_sum edgeF (segInc ⟨0, of_decide_eq_true rfl⟩ ⟨4, of_decide_eq_true rfl⟩) [(⟨3, of_decide_eq_true rfl⟩, 1), (⟨28, of_decide_eq_true rfl⟩, -1), (⟨22, of_decide_eq_true rfl⟩, -1)] (by decide +kernel)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeF, edgeArr, add_zero, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
        have s1 := hskew (pt x y 4) (pt x y 6); have s2 := hskew (pt x y 6) (pt x y 8); dsimp only [pt] at h064 h086 s1 s2 ⊢; linarith only [h064, h086, s1, s2]
      · rw [sum_eq_list_sum edgeF (segInc ⟨0, of_decide_eq_true rfl⟩ ⟨6, of_decide_eq_true rfl⟩) [(⟨3, of_decide_eq_true rfl⟩, 1), (⟨28, of_decide_eq_true rfl⟩, -1)] (by decide +kernel)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeF, edgeArr, add_zero, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
        have s1 := hskew (pt x y 6) (pt x y 8); dsimp only [pt] at h086 s1 ⊢; linarith only [h086, s1]
      · rw [sum_eq_list_sum edgeF (segInc ⟨0, of_decide_eq_true rfl⟩ ⟨7, of_decide_eq_true rfl⟩) [(⟨2, of_decide_eq_true rfl⟩, 1), (⟨25, of_decide_eq_true rfl⟩, 1)] (by decide +kernel)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeF, edgeArr, add_zero, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
        dsimp only [pt] at h057 ⊢; linarith only [h057]
      · rw [sum_eq_list_sum edgeF (segInc ⟨1, of_decide_eq_true rfl⟩ ⟨5, of_decide_eq_true rfl⟩) [(⟨8, of_decide_eq_true rfl⟩, 1), (⟨25, of_decide_eq_true rfl⟩, -1)] (by decide +kernel)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeF, edgeArr, add_zero, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
        have s1 := hskew (pt x y 1) (pt x y 5); have s2 := hskew (pt x y 1) (pt x y 7); dsimp only [pt] at h571 s1 s2 ⊢; linarith only [h571, s1, s2]
      · rw [sum_eq_list_sum edgeF (segInc ⟨4, of_decide_eq_true rfl⟩ ⟨8, of_decide_eq_true rfl⟩) [(⟨22, of_decide_eq_true rfl⟩, 1), (⟨28, of_decide_eq_true rfl⟩, 1)] (by decide +kernel)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeF, edgeArr, add_zero, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
        have s1 := hskew (pt x y 4) (pt x y 8); have s2 := hskew (pt x y 4) (pt x y 6); have s3 := hskew (pt x y 6) (pt x y 8); dsimp only [pt] at h864 s1 s2 s3 ⊢; linarith only [h864, s1, s2, s3]
  have hedge : ∀ e : Fin 30, ((edgeTerms e).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir e : ℝ) * val x y WPoly := by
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
    · exact edge_val_26 x y
    · exact edge_val_27 x y
    · exact edge_val_28 x y
    · exact edge_val_29 x y
  have hbdry : ∑ e : Fin 30, (bDir e : ℝ) * edgeF e = (5 : ℝ) * boundary F (pt x y 0) (pt x y 1) (pt x y 2) (pt x y 3) (pt x y 4) := by
    rw [sum_eq_list_sum edgeF bDir bdryList bdry_list_ok]
    simp only [bdryList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeF, edgeArr, boundary, add_zero, Int.cast_ofNat, Int.cast_neg]
    have s40 := hskew (pt x y 0) (pt x y 4); have s17 := hskew (pt x y 1) (pt x y 7); have s46 := hskew (pt x y 4) (pt x y 6); have s68 := hskew (pt x y 6) (pt x y 8)
    dsimp only [pt] at h071 h057 h064 h086 s40 s17 s46 s68 ⊢; linarith only [h071, h057, h064, h086, s40, s17, s46, s68]
  change ∑ t : Fin 68, (sgn t : ℝ) * val x y (CPoly t) *
      circulation F (pt x y (triIdx t).1) (pt x y (triIdx t).2.1) (pt x y (triIdx t).2.2) =
    (5 : ℝ) * val x y WPoly * boundary F (pt x y 0) (pt x y 1) (pt x y 2) (pt x y 3) (pt x y 4)
  exact edge_balance_fast (pt x y) triIdx sgn CPoly WPoly edgeF _ segInc usedPair edgeTerms bDir F used_tri hseg tri_inc_ok hedge hbdry

theorem sliver_open {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Published (Skew.beveled 1 (uAX x y) (vAX x y)) 5 := by
  have hu1 : uAX x y < 1 := uAX_lt_one hx hy
  have hsz := bevel_size (uAX_pos hx hy) hu1 (vAX_pos hx hy) ((vAX_lt_uAX hx hy).trans hu1)
  exact published_of_shared hsz.pent hsz.order.cycle hx.le hy.le (gScaleAX_pos hx hy)
    (Xblk x y) (Yblk x y) (Zblk x y) (Xblk_mem hx hy) (Yblk_mem hx hy) (Zblk_mem hx hy)
    MPoly TrPoly M_nn M_row M_col (triPts x y) sgn sgn_pm DPoly CPoly
    (det_tri hx hy) (D_ne hx hy) slot slot_none_zero (det_slot_ne hx hy)
    circ_slot_eq agg_ok WPoly (val_pos_of_anyPos hx hy WPoly W_nn W_pos_b) (edge_balance hx hy)

theorem five_sliver {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) (1/5))
    (hs : sx u v ∈ Ioo (49/25:ℝ) 2) : Published (Skew.beveled 1 u v) 5 := by
  obtain ⟨x,y,hx,hy,hU,hV⟩ := parametrizes hu hv hs
  have eV := (v_strip hx hy).trans hV
  have eS := s_strip hx hy
  rw [eV] at eS
  have he := sx_identity (u:=uAX x y) ⟨uAX_pos hx hy,uAX_lt_one hx hy⟩
    (v:=v) ⟨hv.1,by linarith [hv.2]⟩ (stripS x)
  rw [eS,sub_self,mul_zero] at he
  have eU : uAX x y = u := by
    rw [← hU,stripU,hV,inverse,eq_div_iff (high_pos (stripS_mem hx).2 hv).ne']
    linarith only [he]
  simpa only [eU,eV] using sliver_open hx hy

end PentMix.Table.Param.SkewFiveSliver
