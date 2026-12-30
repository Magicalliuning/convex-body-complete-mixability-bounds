import SkewFiveAXData
import SkewAxis

/-! End-to-end proof of 5-copy complete mixability for Region AX (`0 < u, v ≤ 6/25`). -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.SkewFiveAX
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open PentMix.Table.Param.SkewOut PentMix.Table.Param.SkewFive
open PentMix.Table.Param.SkewFiveFast PentMix.Table.Param.SkewAxis
open PentMix.Table.Param.Bi PentMix.Table.Param.Birkhoff Normalize

def rP : Poly := [[46875, 93750, 46875], [151875, 315000, 163125], [163125, 346050, 182925], [58125, 124800, 66675]]
def uRP : Poly := [[], [11250, 22500, 11250], [25200, 53100, 27900], [13950, 29952, 16002]]
def vRP : Poly := [[], [0, 11250, 11250], [0, 25200, 27900], [0, 13950, 16002]]
def sxRP : Poly := [[78125, 156250, 78125], [271875, 562500, 290625], [309375, 651750, 346875], [115625, 245500, 133295]]
def syRP : Poly := [[78125, 156250, 78125], [253125, 543750, 290625], [276375, 623250, 346875], [101375, 234670, 133295]]
def gNumP : Poly := [[1]]
def gDenP : Poly := [[2197265625, 6591796875, 6591796875, 2197265625], [14238281250, 43769531250, 44824218750, 15292968750], [38358984375, 120350390625, 125750390625, 43758984375], [54998437500, 175481437500, 186413062500, 65930062500], [44265234375, 143160328125, 154109368125, 55214274375], [18963281250, 61981031250, 67410798750, 24393048750], [3378515625, 11129484375, 12196524375, 4445555625]]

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

def uAX (x : ℝ) : ℝ := 6 * x / (25 * (1 + x))
def vAX (x y : ℝ) : ℝ := 6 * x * y / (25 * (1 + x) * (1 + y))
lemma uAX_pos {x : ℝ} (hx : 0 < x) : 0 < uAX x := by unfold uAX; positivity
lemma uAX_lt_6d25 {x : ℝ} (hx : 0 < x) : uAX x < 6 / 25 := by
  unfold uAX; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
lemma vAX_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < vAX x y := by unfold vAX; positivity
lemma vAX_lt_uAX {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : vAX x y < uAX x := by
  unfold vAX uAX; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
private theorem uAX_div_ok : Bi.eq (times [[], [6]] rP) (times [[25], [25]] uRP) = true := by decide +kernel
private theorem vAX_div_ok : Bi.eq (times [[], [0, 6]] rP) (times [[25, 25], [25, 25]] vRP) = true := by decide +kernel
private lemma uAX_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : uAX x = uRAX x y / rAX x y := by
  have h := Bi.verified _ _ uAX_div_ok x y
  have h1 : val x y [[], [6]] = 6 * x := by simp [val, atR]; ring
  have h2 : val x y [[25], [25]] = 25 * (1 + x) := by simp [val, atR]; ring
  rw [times_apply, times_apply, h1, h2] at h
  have hr : val x y rP ≠ 0 := (rAX_pos hx hy).ne'; have hd : 25 * (1 + x) ≠ 0 := by positivity
  unfold uAX uRAX rAX; rw [div_eq_div_iff hd hr]; linear_combination h
private lemma vAX_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : vAX x y = vRAX x y / rAX x y := by
  have h := Bi.verified _ _ vAX_div_ok x y
  have h1 : val x y [[], [0, 6]] = 6 * x * y := by simp [val, atR]; ring
  have h2 : val x y [[25, 25], [25, 25]] = 25 * (1 + x) * (1 + y) := by simp [val, atR]; ring
  rw [times_apply, times_apply, h1, h2] at h
  have hr : val x y rP ≠ 0 := (rAX_pos hx hy).ne'; have hd : 25 * (1 + x) * (1 + y) ≠ 0 := by positivity
  unfold vAX vRAX rAX; rw [div_eq_div_iff hd hr]; linear_combination h
private theorem sxAX_ok : Bi.eq (scalePoly 3 (times sxRP (denPoly rP uRP vRP))) (scalePoly 5 (plus (times rP (denPoly rP uRP vRP)) (plus (times uRP (times rP rP)) (times (times vRP vRP) (subP rP uRP))))) = true := by decide +kernel
private theorem syAX_ok : Bi.eq (scalePoly 3 (times syRP (denPoly rP uRP vRP))) (scalePoly 5 (plus (times rP (denPoly rP uRP vRP)) (plus (times vRP (times rP rP)) (times (times uRP uRP) (subP rP vRP))))) = true := by decide +kernel
private lemma sxAX_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : sx (uAX x) (vAX x y) = sxRAX x y / rAX x y := by
  rw [uAX_eq_div hx hy, vAX_eq_div hx hy]
  exact sx_eq_div_of_poly rP uRP vRP sxRP (rAX_pos hx hy) (by change 0 < uRAX x y / rAX x y; rw [← uAX_eq_div hx hy]; exact uAX_pos hx) (by change uRAX x y / rAX x y < 1; rw [← uAX_eq_div hx hy]; exact (uAX_lt_6d25 hx).trans (by norm_num)) (by change 0 < vRAX x y / rAX x y; rw [← vAX_eq_div hx hy]; exact vAX_pos hx hy) (by change vRAX x y / rAX x y < 1; rw [← vAX_eq_div hx hy]; exact (vAX_lt_uAX hx hy).trans ((uAX_lt_6d25 hx).trans (by norm_num))) sxAX_ok
private lemma syAX_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : sy (uAX x) (vAX x y) = syRAX x y / rAX x y := by
  rw [uAX_eq_div hx hy, vAX_eq_div hx hy]
  exact sy_eq_div_of_poly rP uRP vRP syRP (rAX_pos hx hy) (by change 0 < uRAX x y / rAX x y; rw [← uAX_eq_div hx hy]; exact uAX_pos hx) (by change uRAX x y / rAX x y < 1; rw [← uAX_eq_div hx hy]; exact (uAX_lt_6d25 hx).trans (by norm_num)) (by change 0 < vRAX x y / rAX x y; rw [← vAX_eq_div hx hy]; exact vAX_pos hx hy) (by change vRAX x y / rAX x y < 1; rw [← vAX_eq_div hx hy]; exact (vAX_lt_uAX hx hy).trans ((uAX_lt_6d25 hx).trans (by norm_num))) syAX_ok
private theorem sx_le_two_AX_nn : nn (subP (scalePoly 2 rP) sxRP) = true := by decide +kernel
lemma sx_le_two_AX {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : sx (uAX x) (vAX x y) ≤ 2 := by
  rw [sxAX_eq_div hx hy, div_le_iff₀ (rAX_pos hx hy)]
  have h := Bi.nonneg _ sx_le_two_AX_nn hx.le hy.le; simp only [val_subP, val_scalePoly, Int.cast_ofNat] at h
  change 0 ≤ 2 * rAX x y - sxRAX x y at h; linarith

def pt (x y : ℝ) : Fin 9 → E
  | 0 => O
  | 1 => B 1
  | 2 => C 1 (uAX x)
  | 3 => D 1 (vAX x y)
  | 4 => E₀ 1
  | 5 => xy (sx (uAX x) (vAX x y) - 1 - vAX x y) 0
  | 6 => xy 0 (sy (uAX x) (vAX x y) - 1)
  | 7 => xy (sx (uAX x) (vAX x y) - 1) 0
  | 8 => xy 0 (sy (uAX x) (vAX x y) - 1 - uAX x)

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
  | 1 => [[46875, 93750, 46875], [151875, 315000, 163125], [163125, 346050, 182925], [58125, 124800, 66675]]
  | 2 => [[46875, 93750, 46875], [151875, 315000, 163125], [163125, 346050, 182925], [58125, 124800, 66675]]
  | 3 => [[], [0, 11250, 11250], [0, 25200, 27900], [0, 13950, 16002]]
  | 4 => []
  | 5 => [[31250, 62500, 31250], [120000, 236250, 116250], [146250, 280500, 136050], [57500, 106750, 50618]]
  | 6 => []
  | 7 => [[31250, 62500, 31250], [120000, 247500, 127500], [146250, 305700, 163950], [57500, 120700, 66620]]
  | _ => []
def pY (k : Fin 9) : Poly := match k.1 with
  | 0 => []
  | 1 => []
  | 2 => [[], [11250, 22500, 11250], [25200, 53100, 27900], [13950, 29952, 16002]]
  | 3 => [[46875, 93750, 46875], [151875, 315000, 163125], [163125, 346050, 182925], [58125, 124800, 66675]]
  | 4 => [[46875, 93750, 46875], [151875, 315000, 163125], [163125, 346050, 182925], [58125, 124800, 66675]]
  | 5 => []
  | 6 => [[31250, 62500, 31250], [101250, 228750, 127500], [113250, 277200, 163950], [43250, 109870, 66620]]
  | 7 => []
  | _ => [[31250, 62500, 31250], [90000, 206250, 116250], [88050, 224100, 136050], [29300, 79918, 50618]]
def detP (a b c : Fin 9) : Poly :=
  subP (times (subP (pX b) (pX a)) (subP (pY c) (pY a)))
    (times (subP (pY b) (pY a)) (subP (pX c) (pX a)))
def qFacP : Poly := [[1, 1]]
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
    all_goals (try rw [uAX_eq_div hx hy])
    all_goals (try rw [vAX_eq_div hx hy])
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAX, uRAX, vRAX, sxRAX, syRAX, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAX_eq_div hx hy])
    all_goals (try rw [syAX_eq_div hx hy])
    all_goals (try rw [uAX_eq_div hx hy])
    all_goals (try rw [vAX_eq_div hx hy])
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAX, uRAX, vRAX, sxRAX, syRAX, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAX_eq_div hx hy])
    all_goals (try rw [syAX_eq_div hx hy])
    all_goals (try rw [uAX_eq_div hx hy])
    all_goals (try rw [vAX_eq_div hx hy])
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAX, uRAX, vRAX, sxRAX, syRAX, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAX_eq_div hx hy])
    all_goals (try rw [syAX_eq_div hx hy])
    all_goals (try rw [uAX_eq_div hx hy])
    all_goals (try rw [vAX_eq_div hx hy])
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAX, uRAX, vRAX, sxRAX, syRAX, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAX_eq_div hx hy])
    all_goals (try rw [syAX_eq_div hx hy])
    all_goals (try rw [uAX_eq_div hx hy])
    all_goals (try rw [vAX_eq_div hx hy])
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAX, uRAX, vRAX, sxRAX, syRAX, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAX_eq_div hx hy])
    all_goals (try rw [syAX_eq_div hx hy])
    all_goals (try rw [uAX_eq_div hx hy])
    all_goals (try rw [vAX_eq_div hx hy])
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAX, uRAX, vRAX, sxRAX, syRAX, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAX_eq_div hx hy])
    all_goals (try rw [syAX_eq_div hx hy])
    all_goals (try rw [uAX_eq_div hx hy])
    all_goals (try rw [vAX_eq_div hx hy])
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAX, uRAX, vRAX, sxRAX, syRAX, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAX_eq_div hx hy])
    all_goals (try rw [syAX_eq_div hx hy])
    all_goals (try rw [uAX_eq_div hx hy])
    all_goals (try rw [vAX_eq_div hx hy])
    all_goals (simp only [val_subP, val_scalePoly, hval_nil, rAX, uRAX, vRAX, sxRAX, syRAX, Int.cast_ofNat]; try field_simp [hr']; try ring)
  · dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr]
    apply congrArg₂ xy
    all_goals (try rw [sxAX_eq_div hx hy])
    all_goals (try rw [syAX_eq_div hx hy])
    all_goals (try rw [uAX_eq_div hx hy])
    all_goals (try rw [vAX_eq_div hx hy])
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

def xIdx (r : Fin 20) (i : Fin 5) : Fin 9 := match r.1, i.1 with
  | 0, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 0, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 0, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 0, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 0, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 1, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 1, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 1, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 1, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 1, 4 => ⟨8, of_decide_eq_true rfl⟩
  | 2, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 2, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 2, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 2, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 2, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 3, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 3, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 3, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 3, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 3, 4 => ⟨8, of_decide_eq_true rfl⟩
  | 4, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 4, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 4, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 4, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 4, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 5, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 5, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 5, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 5, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 5, 4 => ⟨8, of_decide_eq_true rfl⟩
  | 6, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 6, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 6, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 6, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 6, 4 => ⟨8, of_decide_eq_true rfl⟩
  | 7, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 7, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 7, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 7, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 7, 4 => ⟨8, of_decide_eq_true rfl⟩
  | 8, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 8, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 8, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 8, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 8, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 9, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 9, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 9, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 9, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 9, 4 => ⟨8, of_decide_eq_true rfl⟩
  | 10, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 10, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 10, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 10, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 10, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 11, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 11, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 11, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 11, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 11, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 12, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 12, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 12, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 12, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 12, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 13, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 13, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 13, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 13, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 13, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 14, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 14, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 14, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 14, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 14, 4 => ⟨8, of_decide_eq_true rfl⟩
  | 15, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 15, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 15, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 15, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 15, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 16, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 16, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 16, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 16, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 16, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 17, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 17, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 17, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 17, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 17, 4 => ⟨8, of_decide_eq_true rfl⟩
  | 18, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 18, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 18, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 18, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 18, 4 => ⟨8, of_decide_eq_true rfl⟩
  | 19, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 19, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 19, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 19, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 19, 4 => ⟨6, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩

def yIdx (r : Fin 20) (i : Fin 5) : Fin 9 := match r.1, i.1 with
  | 0, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 0, 1 => ⟨5, of_decide_eq_true rfl⟩
  | 0, 2 => ⟨0, of_decide_eq_true rfl⟩
  | 0, 3 => ⟨6, of_decide_eq_true rfl⟩
  | 0, 4 => ⟨3, of_decide_eq_true rfl⟩
  | 1, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 1, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 1, 2 => ⟨8, of_decide_eq_true rfl⟩
  | 1, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 1, 4 => ⟨7, of_decide_eq_true rfl⟩
  | 2, 0 => ⟨3, of_decide_eq_true rfl⟩
  | 2, 1 => ⟨5, of_decide_eq_true rfl⟩
  | 2, 2 => ⟨0, of_decide_eq_true rfl⟩
  | 2, 3 => ⟨6, of_decide_eq_true rfl⟩
  | 2, 4 => ⟨1, of_decide_eq_true rfl⟩
  | 3, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 3, 1 => ⟨0, of_decide_eq_true rfl⟩
  | 3, 2 => ⟨7, of_decide_eq_true rfl⟩
  | 3, 3 => ⟨8, of_decide_eq_true rfl⟩
  | 3, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 4, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 4, 1 => ⟨6, of_decide_eq_true rfl⟩
  | 4, 2 => ⟨0, of_decide_eq_true rfl⟩
  | 4, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 4, 4 => ⟨5, of_decide_eq_true rfl⟩
  | 5, 0 => ⟨8, of_decide_eq_true rfl⟩
  | 5, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 5, 2 => ⟨7, of_decide_eq_true rfl⟩
  | 5, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 5, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 6, 0 => ⟨4, of_decide_eq_true rfl⟩
  | 6, 1 => ⟨8, of_decide_eq_true rfl⟩
  | 6, 2 => ⟨7, of_decide_eq_true rfl⟩
  | 6, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 6, 4 => ⟨2, of_decide_eq_true rfl⟩
  | 7, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 7, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 7, 2 => ⟨0, of_decide_eq_true rfl⟩
  | 7, 3 => ⟨8, of_decide_eq_true rfl⟩
  | 7, 4 => ⟨7, of_decide_eq_true rfl⟩
  | 8, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 8, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 8, 2 => ⟨5, of_decide_eq_true rfl⟩
  | 8, 3 => ⟨6, of_decide_eq_true rfl⟩
  | 8, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 9, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 9, 1 => ⟨8, of_decide_eq_true rfl⟩
  | 9, 2 => ⟨0, of_decide_eq_true rfl⟩
  | 9, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 9, 4 => ⟨7, of_decide_eq_true rfl⟩
  | 10, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 10, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 10, 2 => ⟨0, of_decide_eq_true rfl⟩
  | 10, 3 => ⟨6, of_decide_eq_true rfl⟩
  | 10, 4 => ⟨5, of_decide_eq_true rfl⟩
  | 11, 0 => ⟨3, of_decide_eq_true rfl⟩
  | 11, 1 => ⟨6, of_decide_eq_true rfl⟩
  | 11, 2 => ⟨5, of_decide_eq_true rfl⟩
  | 11, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 11, 4 => ⟨1, of_decide_eq_true rfl⟩
  | 12, 0 => ⟨5, of_decide_eq_true rfl⟩
  | 12, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 12, 2 => ⟨6, of_decide_eq_true rfl⟩
  | 12, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 12, 4 => ⟨1, of_decide_eq_true rfl⟩
  | 13, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 13, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 13, 2 => ⟨6, of_decide_eq_true rfl⟩
  | 13, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 13, 4 => ⟨5, of_decide_eq_true rfl⟩
  | 14, 0 => ⟨7, of_decide_eq_true rfl⟩
  | 14, 1 => ⟨8, of_decide_eq_true rfl⟩
  | 14, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 14, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 14, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 15, 0 => ⟨5, of_decide_eq_true rfl⟩
  | 15, 1 => ⟨6, of_decide_eq_true rfl⟩
  | 15, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 15, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 15, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 16, 0 => ⟨5, of_decide_eq_true rfl⟩
  | 16, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 16, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 16, 3 => ⟨6, of_decide_eq_true rfl⟩
  | 16, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 17, 0 => ⟨7, of_decide_eq_true rfl⟩
  | 17, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 17, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 17, 3 => ⟨8, of_decide_eq_true rfl⟩
  | 17, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 18, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 18, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 18, 2 => ⟨7, of_decide_eq_true rfl⟩
  | 18, 3 => ⟨8, of_decide_eq_true rfl⟩
  | 18, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 19, 0 => ⟨3, of_decide_eq_true rfl⟩
  | 19, 1 => ⟨6, of_decide_eq_true rfl⟩
  | 19, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 19, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 19, 4 => ⟨5, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩

def zIdx (r : Fin 20) (i : Fin 5) : Fin 9 := match r.1, i.1 with
  | 0, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 0, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 0, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 0, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 0, 4 => ⟨8, of_decide_eq_true rfl⟩
  | 1, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 1, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 1, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 1, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 1, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 2, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 2, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 2, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 2, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 2, 4 => ⟨8, of_decide_eq_true rfl⟩
  | 3, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 3, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 3, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 3, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 3, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 4, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 4, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 4, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 4, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 4, 4 => ⟨8, of_decide_eq_true rfl⟩
  | 5, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 5, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 5, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 5, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 5, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 6, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 6, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 6, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 6, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 6, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 7, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 7, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 7, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 7, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 7, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 8, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 8, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 8, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 8, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 8, 4 => ⟨8, of_decide_eq_true rfl⟩
  | 9, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 9, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 9, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 9, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 9, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 10, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 10, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 10, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 10, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 10, 4 => ⟨8, of_decide_eq_true rfl⟩
  | 11, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 11, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 11, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 11, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 11, 4 => ⟨8, of_decide_eq_true rfl⟩
  | 12, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 12, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 12, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 12, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 12, 4 => ⟨8, of_decide_eq_true rfl⟩
  | 13, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 13, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 13, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 13, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 13, 4 => ⟨8, of_decide_eq_true rfl⟩
  | 14, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 14, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 14, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 14, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 14, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 15, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 15, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 15, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 15, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 15, 4 => ⟨8, of_decide_eq_true rfl⟩
  | 16, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 16, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 16, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 16, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 16, 4 => ⟨8, of_decide_eq_true rfl⟩
  | 17, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 17, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 17, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 17, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 17, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 18, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 18, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 18, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 18, 3 => ⟨5, of_decide_eq_true rfl⟩
  | 18, 4 => ⟨6, of_decide_eq_true rfl⟩
  | 19, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 19, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 19, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 19, 3 => ⟨7, of_decide_eq_true rfl⟩
  | 19, 4 => ⟨8, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩

def Xblk (x y : ℝ) (r : Fin 20) (i : Fin 5) : E := pt x y (xIdx r i)
def Yblk (x y : ℝ) (r : Fin 20) (i : Fin 5) : E := pt x y (yIdx r i)
def Zblk (x y : ℝ) (r : Fin 20) (i : Fin 5) : E := pt x y (zIdx r i)

def baseCol0 : Fin 5 → Fin 9 := ![⟨0, of_decide_eq_true rfl⟩, ⟨1, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
def baseCol1 : Fin 5 → Fin 9 := ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩, ⟨8, of_decide_eq_true rfl⟩]

def XblkWhich (r : Fin 20) : Bool := match r.1 with
  | 0 => true
  | 1 => false
  | 2 => true
  | 3 => false
  | 4 => true
  | 5 => false
  | 6 => false
  | 7 => false
  | 8 => true
  | 9 => false
  | 10 => true
  | 11 => true
  | 12 => true
  | 13 => true
  | 14 => false
  | 15 => true
  | 16 => true
  | 17 => false
  | 18 => false
  | _ => true
def XblkPerm (r : Fin 20) (i : Fin 5) : Fin 5 := match r.1, i.1 with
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
  | 17, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 17, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 17, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 17, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 17, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 18, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 18, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 18, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 18, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 18, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 19, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 19, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 19, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 19, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 19, 4 => ⟨4, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩
private theorem Xblk_perm_inj : ∀ r : Fin 20, ∀ i j : Fin 5, XblkPerm r i = XblkPerm r j → i = j := by decide +kernel
private theorem Xblk_perm_eq : ∀ r : Fin 20, ∀ i : Fin 5, xIdx r i = (if XblkWhich r then baseCol0 else baseCol1) (XblkPerm r i) := by decide +kernel
private lemma Xblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 20) :
    Xblk x y r ∈ Slice5 (uAX x) (vAX x y) := by
  have hbase := AX_valid (uAX_pos hx) ((uAX_lt_6d25 hx).trans (by norm_num)) (vAX_pos hx hy) (vAX_lt_uAX hx hy) (sx_le_two_AX hx hy)
  have hb : (fun i => pt x y ((if XblkWhich r then baseCol0 else baseCol1) i)) ∈ Slice5 (uAX x) (vAX x y) := by
    cases hw : XblkWhich r <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · convert hbase.2 using 1; ext i; fin_cases i <;> rfl
    · convert hbase.1 using 1; ext i; fin_cases i <;> rfl
  exact slice5_of_perm (pt x y) _ (xIdx r) hb (XblkPerm r) (Xblk_perm_inj r) (Xblk_perm_eq r)

def YblkWhich (r : Fin 20) : Bool := match r.1 with
  | 0 => true
  | 1 => false
  | 2 => true
  | 3 => false
  | 4 => true
  | 5 => false
  | 6 => false
  | 7 => false
  | 8 => true
  | 9 => false
  | 10 => true
  | 11 => true
  | 12 => true
  | 13 => true
  | 14 => false
  | 15 => true
  | 16 => true
  | 17 => false
  | 18 => false
  | _ => true
def YblkPerm (r : Fin 20) (i : Fin 5) : Fin 5 := match r.1, i.1 with
  | 0, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 0, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 0, 2 => ⟨0, of_decide_eq_true rfl⟩
  | 0, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 0, 4 => ⟨2, of_decide_eq_true rfl⟩
  | 1, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 1, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 1, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 1, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 1, 4 => ⟨3, of_decide_eq_true rfl⟩
  | 2, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 2, 1 => ⟨3, of_decide_eq_true rfl⟩
  | 2, 2 => ⟨0, of_decide_eq_true rfl⟩
  | 2, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 2, 4 => ⟨1, of_decide_eq_true rfl⟩
  | 3, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 3, 1 => ⟨0, of_decide_eq_true rfl⟩
  | 3, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 3, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 3, 4 => ⟨2, of_decide_eq_true rfl⟩
  | 4, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 4, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 4, 2 => ⟨0, of_decide_eq_true rfl⟩
  | 4, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 4, 4 => ⟨3, of_decide_eq_true rfl⟩
  | 5, 0 => ⟨4, of_decide_eq_true rfl⟩
  | 5, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 5, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 5, 3 => ⟨1, of_decide_eq_true rfl⟩
  | 5, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 6, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 6, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 6, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 6, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 6, 4 => ⟨1, of_decide_eq_true rfl⟩
  | 7, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 7, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 7, 2 => ⟨0, of_decide_eq_true rfl⟩
  | 7, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 7, 4 => ⟨3, of_decide_eq_true rfl⟩
  | 8, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 8, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 8, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 8, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 8, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 9, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 9, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 9, 2 => ⟨0, of_decide_eq_true rfl⟩
  | 9, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 9, 4 => ⟨3, of_decide_eq_true rfl⟩
  | 10, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 10, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 10, 2 => ⟨0, of_decide_eq_true rfl⟩
  | 10, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 10, 4 => ⟨3, of_decide_eq_true rfl⟩
  | 11, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 11, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 11, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 11, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 11, 4 => ⟨1, of_decide_eq_true rfl⟩
  | 12, 0 => ⟨3, of_decide_eq_true rfl⟩
  | 12, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 12, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 12, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 12, 4 => ⟨1, of_decide_eq_true rfl⟩
  | 13, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 13, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 13, 2 => ⟨4, of_decide_eq_true rfl⟩
  | 13, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 13, 4 => ⟨3, of_decide_eq_true rfl⟩
  | 14, 0 => ⟨3, of_decide_eq_true rfl⟩
  | 14, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 14, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 14, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 14, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 15, 0 => ⟨3, of_decide_eq_true rfl⟩
  | 15, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 15, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 15, 3 => ⟨2, of_decide_eq_true rfl⟩
  | 15, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 16, 0 => ⟨3, of_decide_eq_true rfl⟩
  | 16, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 16, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 16, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 16, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 17, 0 => ⟨3, of_decide_eq_true rfl⟩
  | 17, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 17, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 17, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 17, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 18, 0 => ⟨1, of_decide_eq_true rfl⟩
  | 18, 1 => ⟨2, of_decide_eq_true rfl⟩
  | 18, 2 => ⟨3, of_decide_eq_true rfl⟩
  | 18, 3 => ⟨4, of_decide_eq_true rfl⟩
  | 18, 4 => ⟨0, of_decide_eq_true rfl⟩
  | 19, 0 => ⟨2, of_decide_eq_true rfl⟩
  | 19, 1 => ⟨4, of_decide_eq_true rfl⟩
  | 19, 2 => ⟨1, of_decide_eq_true rfl⟩
  | 19, 3 => ⟨0, of_decide_eq_true rfl⟩
  | 19, 4 => ⟨3, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩
private theorem Yblk_perm_inj : ∀ r : Fin 20, ∀ i j : Fin 5, YblkPerm r i = YblkPerm r j → i = j := by decide +kernel
private theorem Yblk_perm_eq : ∀ r : Fin 20, ∀ i : Fin 5, yIdx r i = (if YblkWhich r then baseCol0 else baseCol1) (YblkPerm r i) := by decide +kernel
private lemma Yblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 20) :
    Yblk x y r ∈ Slice5 (uAX x) (vAX x y) := by
  have hbase := AX_valid (uAX_pos hx) ((uAX_lt_6d25 hx).trans (by norm_num)) (vAX_pos hx hy) (vAX_lt_uAX hx hy) (sx_le_two_AX hx hy)
  have hb : (fun i => pt x y ((if YblkWhich r then baseCol0 else baseCol1) i)) ∈ Slice5 (uAX x) (vAX x y) := by
    cases hw : YblkWhich r <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · convert hbase.2 using 1; ext i; fin_cases i <;> rfl
    · convert hbase.1 using 1; ext i; fin_cases i <;> rfl
  exact slice5_of_perm (pt x y) _ (yIdx r) hb (YblkPerm r) (Yblk_perm_inj r) (Yblk_perm_eq r)

def ZblkWhich (r : Fin 20) : Bool := match r.1 with
  | 0 => false
  | 1 => true
  | 2 => false
  | 3 => true
  | 4 => false
  | 5 => true
  | 6 => true
  | 7 => true
  | 8 => false
  | 9 => true
  | 10 => false
  | 11 => false
  | 12 => false
  | 13 => false
  | 14 => true
  | 15 => false
  | 16 => false
  | 17 => true
  | 18 => true
  | _ => false
def ZblkPerm (r : Fin 20) (i : Fin 5) : Fin 5 := match r.1, i.1 with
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
  | 17, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 17, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 17, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 17, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 17, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 18, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 18, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 18, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 18, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 18, 4 => ⟨4, of_decide_eq_true rfl⟩
  | 19, 0 => ⟨0, of_decide_eq_true rfl⟩
  | 19, 1 => ⟨1, of_decide_eq_true rfl⟩
  | 19, 2 => ⟨2, of_decide_eq_true rfl⟩
  | 19, 3 => ⟨3, of_decide_eq_true rfl⟩
  | 19, 4 => ⟨4, of_decide_eq_true rfl⟩
  | _, _ => ⟨0, of_decide_eq_true rfl⟩
private theorem Zblk_perm_inj : ∀ r : Fin 20, ∀ i j : Fin 5, ZblkPerm r i = ZblkPerm r j → i = j := by decide +kernel
private theorem Zblk_perm_eq : ∀ r : Fin 20, ∀ i : Fin 5, zIdx r i = (if ZblkWhich r then baseCol0 else baseCol1) (ZblkPerm r i) := by decide +kernel
private lemma Zblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 20) :
    Zblk x y r ∈ Slice5 (uAX x) (vAX x y) := by
  have hbase := AX_valid (uAX_pos hx) ((uAX_lt_6d25 hx).trans (by norm_num)) (vAX_pos hx hy) (vAX_lt_uAX hx hy) (sx_le_two_AX hx hy)
  have hb : (fun i => pt x y ((if ZblkWhich r then baseCol0 else baseCol1) i)) ∈ Slice5 (uAX x) (vAX x y) := by
    cases hw : ZblkWhich r <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · convert hbase.2 using 1; ext i; fin_cases i <;> rfl
    · convert hbase.1 using 1; ext i; fin_cases i <;> rfl
  exact slice5_of_perm (pt x y) _ (zIdx r) hb (ZblkPerm r) (Zblk_perm_inj r) (Zblk_perm_eq r)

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
      (5 : ℝ) * val x y WPoly * boundary F O (B 1) (C 1 (uAX x)) (D 1 (vAX x y)) (E₀ 1) := by
  have hskew : ∀ a b, F b a = -F a b := fun a b => by linarith only [hF.1 a b]
  have hval_nil : val x y [] = 0 := rfl
  have hu := uAX_pos hx; have hu_hi := uAX_lt_6d25 hx; have hu1 : uAX x < 1 := hu_hi.trans (by norm_num)
  have hv := vAX_pos hx hy; have hvu := vAX_lt_uAX hx hy; have hv1 : vAX x y < 1 := hvu.trans hu1
  have hsx_le := sx_le_two_AX hx hy
  have hfx_pos := (fx_bounds hu hu1 hv hv1).1
  have hgy_pos := (gy_bounds hu hu1 hv hv1).1
  have hgy_lt := gy_lt_fx hu hu1 hv hvu
  have hsx_gt : 5 / 3 < sx (uAX x) (vAX x y) := by unfold sx; linarith
  have hsy_gt := sy_gt_one_add_u hu hu1 hv hv1
  have hsy_le : sy (uAX x) (vAX x y) ≤ 2 := by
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

theorem ax_open {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Published (Skew.beveled 1 (uAX x) (vAX x y)) 5 := by
  have hu1 : uAX x < 1 := (uAX_lt_6d25 hx).trans (by norm_num)
  have hsz := bevel_size (uAX_pos hx) hu1 (vAX_pos hx hy) ((vAX_lt_uAX hx hy).trans hu1)
  exact published_of_shared hsz.pent hsz.order.cycle hx.le hy.le (gScaleAX_pos hx hy)
    (Xblk x y) (Yblk x y) (Zblk x y) (Xblk_mem hx hy) (Yblk_mem hx hy) (Zblk_mem hx hy)
    MPoly TrPoly M_nn M_row M_col (triPts x y) sgn sgn_pm DPoly CPoly
    (det_tri hx hy) (D_ne hx hy) slot slot_none_zero (det_slot_ne hx hy)
    circ_slot_eq agg_ok WPoly (val_pos_of_anyPos hx hy WPoly W_nn W_pos_b) (edge_balance hx hy)

theorem five_ax_open {u v : ℝ} (hv : 0 < v) (hvu : v < u) (hu_hi : u < 6 / 25) :
    Published (Skew.beveled 1 u v) 5 := by
  let x : ℝ := 25 * u / (6 - 25 * u)
  have hx : 0 < x := div_pos (by linarith) (by linarith)
  let y : ℝ := v / (u - v)
  have hy : 0 < y := div_pos hv (sub_pos.mpr hvu)
  have hu_eq : uAX x = u := by
    have h1 : 6 - 25 * u ≠ 0 := by linarith
    have h1x : 25 * (1 + x) ≠ 0 := by positivity
    have hx_mul : x * (6 - 25 * u) = 25 * u := div_mul_cancel₀ _ h1
    unfold uAX; rw [div_eq_iff h1x]
    linear_combination hx_mul
  have hv_eq : vAX x y = v := by
    have hsplit : vAX x y = uAX x * (y / (1 + y)) := by
      unfold vAX uAX
      field_simp
    have h1 : u - v ≠ 0 := (sub_pos.mpr hvu).ne'
    have h1y : 1 + y ≠ 0 := by positivity
    have hy_mul : y * (u - v) = v := div_mul_cancel₀ _ h1
    rw [hsplit, hu_eq, ← mul_div_assoc, div_eq_iff h1y]
    linear_combination hy_mul
  simpa [hu_eq, hv_eq] using ax_open hx hy

/-- Five-copy complete mixability on the entire lower square `0 < u, v ≤ 6/25`! -/
theorem five_lower_square {u v : ℝ} (hu : 0 < u) (hu_hi : u ≤ 6 / 25) (hv : 0 < v) (hv_hi : v ≤ 6 / 25) :
    Published (Skew.beveled 1 u v) 5 := by
  suffices h : ∀ {a b : ℝ}, 0 < b → b ≤ a → a ≤ 6 / 25 → Published (Skew.beveled 1 a b) 5 by
    rcases le_total v u with hvu | huv
    · exact h hv hvu hu_hi
    · exact exchange_n (h hu huv hv_hi)
  intro a b hb hba ha_hi
  let S : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 6 / 25}
  refine bevel_closure (S := S) (fun p hp => ⟨hp.1.trans hp.2.1, hp.2.2.trans (by norm_num), hp.1,
    (hp.2.1.trans hp.2.2).trans (by norm_num), five_ax_open hp.1 hp.2.1 hp.2.2⟩)
    (lt_of_lt_of_le hb hba) (ha_hi.trans_lt (by norm_num)) hb ((hba.trans ha_hi).trans_lt (by norm_num)) ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min (min (ε / 4) (a / 4)) (b / 4)
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (by linarith)) (by linarith)
  have hδe : δ ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδb : δ ≤ b / 4 := min_le_right _ _
  refine ⟨(a - δ, b - 2 * δ), ⟨by linarith, by linarith, by linarith⟩, ?_⟩
  rw [dist_comm, Prod.dist_eq, max_lt_iff]; dsimp only
  constructor
  · rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]; linarith
  · rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * δ)]; linarith

end PentMix.Table.Param.SkewFiveAX
