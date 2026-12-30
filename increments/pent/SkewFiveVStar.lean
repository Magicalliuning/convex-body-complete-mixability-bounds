import SkewFiveVStarData
import SkewFiveFast

/-! End-to-end proof of 5-copy complete mixability for Region VStar (`[1/5, 1/4]²`). -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.SkewFiveVStar
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open PentMix.Table.Param.SkewOut PentMix.Table.Param.SkewFive
open PentMix.Table.Param.SkewFiveFast
open PentMix.Table.Param.Bi PentMix.Table.Param.Birkhoff Normalize

def rP : Poly := [[32640, 66240, 33600], [66240, 134340, 68100], [33600, 68100, 34500]]
def uRP : Poly := [[6528, 13248, 6720], [14880, 30180, 15300], [8400, 17025, 8625]]
def vRP : Poly := [[6528, 14880, 8400], [13248, 30180, 17025], [6720, 15300, 8625]]
def sxRP : Poly := [[63680, 129600, 66000], [130880, 266100, 135375], [67200, 136500, 69375]]
def syRP : Poly := [[63680, 130880, 67200], [129600, 266100, 136500], [66000, 135375, 69375]]
def gNumP : Poly := [[1]]
def gDenP : Poly := [[1065369600, 3258777600, 3322368000, 1128960000], [3258777600, 9962265600, 10150848000, 3447360000], [3322368000, 10150848000, 10337130000, 3508650000], [1128960000, 3447360000, 3508650000, 1190250000]]
def qFacP : Poly := [[1, 1], [1, 1]]

def rVS (x y : ℝ) : ℝ := val x y rP
def uRVS (x y : ℝ) : ℝ := val x y uRP
def vRVS (x y : ℝ) : ℝ := val x y vRP
def sxRVS (x y : ℝ) : ℝ := val x y sxRP
def syRVS (x y : ℝ) : ℝ := val x y syRP
def gNumVS : ℝ := 1
def gDenVS (x y : ℝ) : ℝ := val x y gDenP
def gScaleVS (x y : ℝ) : ℝ := gNumVS / gDenVS x y

private theorem rP_nn : nn rP = true := by decide +kernel
private theorem rP_pos_b : anyPos rP = true := by decide +kernel
private theorem gDenP_nn : nn gDenP = true := by decide +kernel
private theorem gDenP_pos_b : anyPos gDenP = true := by decide +kernel
lemma rVS_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < rVS x y := val_pos_of_anyPos hx hy rP rP_nn rP_pos_b
lemma gDenVS_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < gDenVS x y := val_pos_of_anyPos hx hy gDenP gDenP_nn gDenP_pos_b
lemma gScaleVS_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < gScaleVS x y := div_pos (by unfold gNumVS; norm_num) (gDenVS_pos hx hy)

def uVS (x : ℝ) : ℝ := (4 + 5 * x) / (20 * (1 + x))
def vVS (y : ℝ) : ℝ := (4 + 5 * y) / (20 * (1 + y))
lemma uVS_pos {x : ℝ} (hx : 0 < x) : 0 < uVS x := by unfold uVS; positivity
lemma uVS_lt_one {x : ℝ} (hx : 0 < x) : uVS x < 1 := by unfold uVS; rw [div_lt_one (by positivity)]; linarith
lemma vVS_pos {y : ℝ} (hy : 0 < y) : 0 < vVS y := by unfold vVS; positivity
lemma vVS_lt_one {y : ℝ} (hy : 0 < y) : vVS y < 1 := by unfold vVS; rw [div_lt_one (by positivity)]; linarith
private theorem uVS_div_ok : Bi.eq (times [[4], [5]] rP) (times [[20], [20]] uRP) = true := by decide +kernel
private theorem vVS_div_ok : Bi.eq (times [[4, 5]] rP) (times [[20, 20]] vRP) = true := by decide +kernel
private lemma uVS_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : uVS x = uRVS x y / rVS x y := by
  have h := Bi.verified _ _ uVS_div_ok x y
  have h1 : val x y [[4], [5]] = 4 + 5 * x := by simp [val, atR]; ring
  have h2 : val x y [[20], [20]] = 20 * (1 + x) := by simp [val, atR]; ring
  rw [times_apply, times_apply, h1, h2] at h
  have hr : val x y rP ≠ 0 := (rVS_pos hx hy).ne'; have hd : 20 * (1 + x) ≠ 0 := by positivity
  unfold uVS uRVS rVS; rw [div_eq_div_iff hd hr]; linear_combination h
private lemma vVS_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : vVS y = vRVS x y / rVS x y := by
  have h := Bi.verified _ _ vVS_div_ok x y
  have h1 : val x y [[4, 5]] = 4 + 5 * y := by simp [val, atR]; ring
  have h2 : val x y [[20, 20]] = 20 * (1 + y) := by simp [val, atR]; ring
  rw [times_apply, times_apply, h1, h2] at h
  have hr : val x y rP ≠ 0 := (rVS_pos hx hy).ne'; have hd : 20 * (1 + y) ≠ 0 := by positivity
  unfold vVS vRVS rVS; rw [div_eq_div_iff hd hr]; linear_combination h
private theorem sxVS_ok : Bi.eq (scalePoly 3 (times sxRP (denPoly rP uRP vRP))) (scalePoly 5 (plus (times rP (denPoly rP uRP vRP)) (plus (times uRP (times rP rP)) (times (times vRP vRP) (subP rP uRP))))) = true := by decide +kernel
private theorem syVS_ok : Bi.eq (scalePoly 3 (times syRP (denPoly rP uRP vRP))) (scalePoly 5 (plus (times rP (denPoly rP uRP vRP)) (plus (times vRP (times rP rP)) (times (times uRP uRP) (subP rP vRP))))) = true := by decide +kernel
private lemma sxVS_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : sx (uVS x) (vVS y) = sxRVS x y / rVS x y :=
  by
    rw [uVS_eq_div hx hy, vVS_eq_div hx hy]
    exact sx_eq_div_of_poly rP uRP vRP sxRP (rVS_pos hx hy)
      (by change 0 < uRVS x y / rVS x y; rw [← uVS_eq_div hx hy]; exact uVS_pos hx)
      (by change uRVS x y / rVS x y < 1; rw [← uVS_eq_div hx hy]; exact uVS_lt_one hx)
      (by change 0 < vRVS x y / rVS x y; rw [← vVS_eq_div hx hy]; exact vVS_pos hy)
      (by change vRVS x y / rVS x y < 1; rw [← vVS_eq_div hx hy]; exact vVS_lt_one hy)
      sxVS_ok
private lemma syVS_eq_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : sy (uVS x) (vVS y) = syRVS x y / rVS x y :=
  by
    rw [uVS_eq_div hx hy, vVS_eq_div hx hy]
    exact sy_eq_div_of_poly rP uRP vRP syRP (rVS_pos hx hy)
      (by change 0 < uRVS x y / rVS x y; rw [← uVS_eq_div hx hy]; exact uVS_pos hx)
      (by change uRVS x y / rVS x y < 1; rw [← uVS_eq_div hx hy]; exact uVS_lt_one hx)
      (by change 0 < vRVS x y / rVS x y; rw [← vVS_eq_div hx hy]; exact vVS_pos hy)
      (by change vRVS x y / rVS x y < 1; rw [← vVS_eq_div hx hy]; exact vVS_lt_one hy)
      syVS_ok

private theorem hx0P_nn : nn (subP sxRP (plus rP vRP)) = true := by decide +kernel
private theorem hx1P_nn : nn (subP (plus (scalePoly 2 rP) vRP) sxRP) = true := by decide +kernel
private theorem hy0P_nn : nn (subP syRP (plus rP uRP)) = true := by decide +kernel
private theorem hy1P_nn : nn (subP (plus (scalePoly 2 rP) uRP) syRP) = true := by decide +kernel
private lemma vs_hx0 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 1 + vVS y ≤ sx (uVS x) (vVS y) := by
  rw [sxVS_eq_div hx hy, vVS_eq_div hx hy]
  have hr := rVS_pos hx hy
  have h := Bi.nonneg _ hx0P_nn hx.le hy.le
  rw [val_subP, plus_apply] at h
  change 0 ≤ sxRVS x y - (rVS x y + vRVS x y) at h
  rw [le_div_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne']
  linarith
private lemma vs_hx1 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : sx (uVS x) (vVS y) ≤ 2 + vVS y := by
  rw [sxVS_eq_div hx hy, vVS_eq_div hx hy]
  have hr := rVS_pos hx hy
  have h := Bi.nonneg _ hx1P_nn hx.le hy.le
  simp only [val_subP, plus_apply, val_scalePoly, Int.cast_ofNat] at h
  change 0 ≤ 2 * rVS x y + vRVS x y - sxRVS x y at h
  rw [div_le_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne']
  linarith
private lemma vs_hy0 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 1 + uVS x ≤ sy (uVS x) (vVS y) := by
  rw [syVS_eq_div hx hy, uVS_eq_div hx hy]
  have hr := rVS_pos hx hy
  have h := Bi.nonneg _ hy0P_nn hx.le hy.le
  rw [val_subP, plus_apply] at h
  change 0 ≤ syRVS x y - (rVS x y + uRVS x y) at h
  rw [le_div_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne']
  linarith
private lemma vs_hy1 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : sy (uVS x) (vVS y) ≤ 2 + uVS x := by
  rw [syVS_eq_div hx hy, uVS_eq_div hx hy]
  have hr := rVS_pos hx hy
  have h := Bi.nonneg _ hy1P_nn hx.le hy.le
  simp only [val_subP, plus_apply, val_scalePoly, Int.cast_ofNat] at h
  change 0 ≤ 2 * rVS x y + uRVS x y - syRVS x y at h
  rw [div_le_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne']
  linarith
/-- Column `M_BE`: `B, E, (sx-1-v, 0), (0, sy-1-u), (v, u)`. -/
private theorem col_MBE {u v : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hx0 : 1 + v ≤ sx u v) (hx1 : sx u v ≤ 2 + v)
    (hy0 : 1 + u ≤ sy u v) (hy1 : sy u v ≤ 2 + u) :
    ![B 1, E₀ 1, xy (sx u v - 1 - v) 0, xy 0 (sy u v - 1 - u), xy v u] ∈ Slice5 u v := by
  have hsz := bevel_size hu hu1 hv hv1
  have hk := hsz.order.cycle
  have h1 : xy (sx u v - 1 - v) 0 ∈ Skew.beveled 1 u v :=
    hsz.mem (by change 0 ≤ sx u v - 1 - v; linarith) le_rfl
      (by change sx u v - 1 - v ≤ 1; linarith) (by change (0 : ℝ) ≤ 1; norm_num)
      (by change 0 ≤ 1 ^ 2 - u * v - (1 - u) * (sx u v - 1 - v) - (1 - v) * 0; nlinarith only [hx1, hu, hu1, hv, hv1])
  have h2 : xy 0 (sy u v - 1 - u) ∈ Skew.beveled 1 u v :=
    hsz.mem le_rfl (by change 0 ≤ sy u v - 1 - u; linarith)
      (by change (0 : ℝ) ≤ 1; norm_num) (by change sy u v - 1 - u ≤ 1; linarith)
      (by change 0 ≤ 1 ^ 2 - u * v - (1 - u) * 0 - (1 - v) * (sy u v - 1 - u); nlinarith only [hy1, hu, hu1, hv, hv1])
  have h3 : xy v u ∈ Skew.beveled 1 u v :=
    hsz.mem hv.le hu.le hv1.le hu1.le
      (by change 0 ≤ 1 ^ 2 - u * v - (1 - u) * v - (1 - v) * u; nlinarith only [hu1, hv1])
  apply mk_slice5 hk.next.mem hk.next.next.next.next.mem h1 h2 h3
  rw [five_centroid_beveled hu hu1 hv hv1]
  ext j; fin_cases j <;> (simp [B, E₀, xy, PiLp.add_apply]; ring)

def pX (k : Fin 8) : Poly := match k.1 with
  | 0 => []
  | 1 => [[32640, 66240, 33600], [66240, 134340, 68100], [33600, 68100, 34500]]
  | 2 => [[32640, 66240, 33600], [66240, 134340, 68100], [33600, 68100, 34500]]
  | 3 => [[6528, 14880, 8400], [13248, 30180, 17025], [6720, 15300, 8625]]
  | 4 => []
  | 5 => [[24512, 48480, 24000], [51392, 101580, 50250], [26880, 53100, 26250]]
  | 6 => []
  | _ => [[6528, 14880, 8400], [13248, 30180, 17025], [6720, 15300, 8625]]
def pY (k : Fin 8) : Poly := match k.1 with
  | 0 => []
  | 1 => []
  | 2 => [[6528, 13248, 6720], [14880, 30180, 15300], [8400, 17025, 8625]]
  | 3 => [[32640, 66240, 33600], [66240, 134340, 68100], [33600, 68100, 34500]]
  | 4 => [[32640, 66240, 33600], [66240, 134340, 68100], [33600, 68100, 34500]]
  | 5 => []
  | 6 => [[24512, 51392, 26880], [48480, 101580, 53100], [24000, 50250, 26250]]
  | _ => [[6528, 13248, 6720], [14880, 30180, 15300], [8400, 17025, 8625]]

def detP (a b c : Fin 8) : Poly :=
  subP (times (subP (pX b) (pX a)) (subP (pY c) (pY a))) (times (subP (pY b) (pY a)) (subP (pX c) (pX a)))
def triIdx (k : Fin 43) : Fin 8 × Fin 8 × Fin 8 := match k.1 with
  | 0 => (⟨0, of_decide_eq_true rfl⟩, ⟨1, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩)
  | 1 => (⟨0, of_decide_eq_true rfl⟩, ⟨1, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩)
  | 2 => (⟨0, of_decide_eq_true rfl⟩, ⟨1, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩)
  | 3 => (⟨0, of_decide_eq_true rfl⟩, ⟨1, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 4 => (⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩)
  | 5 => (⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩)
  | 6 => (⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 7 => (⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 8 => (⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 9 => (⟨0, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩)
  | 10 => (⟨0, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 11 => (⟨0, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 12 => (⟨0, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 13 => (⟨0, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 14 => (⟨0, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 15 => (⟨0, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 16 => (⟨0, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 17 => (⟨1, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩)
  | 18 => (⟨1, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩)
  | 19 => (⟨1, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 20 => (⟨1, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 21 => (⟨1, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩)
  | 22 => (⟨1, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 23 => (⟨1, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 24 => (⟨1, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 25 => (⟨1, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 26 => (⟨1, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 27 => (⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩)
  | 28 => (⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 29 => (⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 30 => (⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 31 => (⟨2, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 32 => (⟨2, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 33 => (⟨2, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 34 => (⟨2, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 35 => (⟨2, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 36 => (⟨3, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩)
  | 37 => (⟨3, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 38 => (⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 39 => (⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 40 => (⟨3, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | 41 => (⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | _ => (⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
theorem rSq_ok : Bi.eq (times gNumP (times rP rP)) (times qFacP gDenP) = true := by decide +kernel
theorem det_poly_ok : ∀ t : Fin 43,
    Bi.eq (detP (triIdx t).1 (triIdx t).2.1 (triIdx t).2.2) (times qFacP (scalePoly (sgn t) (DPoly t))) = true := by decide +kernel

private lemma r_eq_val (x y : ℝ) : val x y rP = rVS x y := rfl
private lemma gNum_eq_val (x y : ℝ) : val x y gNumP = gNumVS := by simp [gNumP, gNumVS, val, atR]
private lemma gDen_eq_val (x y : ℝ) : val x y gDenP = gDenVS x y := rfl

def pt (x y : ℝ) : Fin 8 → E
  | 0 => O
  | 1 => B 1
  | 2 => C 1 (uVS x)
  | 3 => D 1 (vVS y)
  | 4 => E₀ 1
  | 5 => xy (sx (uVS x) (vVS y) - 1 - vVS y) 0
  | 6 => xy 0 (sy (uVS x) (vVS y) - 1 - uVS x)
  | 7 => xy (vVS y) (uVS x)

private def pXExpr (k : Fin 8) : Poly := match k.1 with
  | 0 => [] | 1 => rP | 2 => rP | 3 => vRP | 4 => [] | 5 => subP (subP sxRP rP) vRP | 6 => [] | _ => vRP
private def pYExpr (k : Fin 8) : Poly := match k.1 with
  | 0 => [] | 1 => [] | 2 => uRP | 3 => rP | 4 => rP | 5 => [] | 6 => subP (subP syRP rP) uRP | _ => uRP
private theorem pX_ok : ∀ k : Fin 8, Bi.eq (pX k) (pXExpr k) = true := by decide +kernel
private theorem pY_ok : ∀ k : Fin 8, Bi.eq (pY k) (pYExpr k) = true := by decide +kernel
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
private lemma pt_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (k : Fin 8) :
    pt x y k = xy (val x y (pX k) / rVS x y) (val x y (pY k) / rVS x y) := by
  have hr : val x y rP ≠ 0 := (rVS_pos hx hy).ne'
  have hpx := Bi.verified _ _ (pX_ok k) x y; have hpy := Bi.verified _ _ (pY_ok k) x y
  have hval_nil : val x y [] = 0 := rfl
  rw [hpx, hpy]
  fin_cases k <;> dsimp only [pt, O, B, C, D, E₀, pXExpr, pYExpr] <;> apply congrArg₂ xy
  all_goals (try rw [sxVS_eq_div hx hy])
  all_goals (try rw [syVS_eq_div hx hy])
  all_goals (try rw [uVS_eq_div hx hy])
  all_goals (try rw [vVS_eq_div hx hy])
  all_goals (simp only [val_subP, val_scalePoly, hval_nil, rVS, uRVS, vRVS, sxRVS, syRVS,
    Int.cast_ofNat]; try field_simp [hr]; try ring)

def triPts (x y : ℝ) (t : Fin 43) : E × E × E := (pt x y (triIdx t).1, pt x y (triIdx t).2.1, pt x y (triIdx t).2.2)
private lemma det_tri {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : Fin 43) :
    det (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 = gScaleVS x y * ((sgn t : ℝ) * val x y (DPoly t)) := by
  have h1 := Bi.verified _ _ (det_poly_ok t) x y
  have h2 := Bi.verified _ _ rSq_ok x y
  simp only [detP, times_apply, val_subP, val_scalePoly] at h1
  simp only [times_apply, gNum_eq_val, r_eq_val, gDen_eq_val] at h2
  have hr := (rVS_pos hx hy).ne'; have hg := (gDenVS_pos hx hy).ne'
  dsimp only [triPts]; rw [pt_eq hx hy, pt_eq hx hy, pt_eq hx hy, det_xy_div hr, gScaleVS]
  field_simp [hr, hg]; rw [h1]; linear_combination -((sgn t : ℝ) * val x y (DPoly t)) * h2

private lemma D_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : Fin 43) : val x y (DPoly t) ≠ 0 :=
  (val_pos_of_anyPos hx hy (DPoly t) (D_nn t) (D_pos_b t)).ne'
private lemma sgn_pm (t : Fin 43) : sgn t = 1 ∨ sgn t = -1 := by revert t; decide +kernel
private lemma det_tri_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : Fin 43) :
    det (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 ≠ 0 := by
  rw [det_tri hx hy t]
  have hs : (sgn t : ℝ) ≠ 0 := by rcases sgn_pm t with h | h <;> simp [h]
  exact mul_ne_zero (gScaleVS_pos hx hy).ne' (mul_ne_zero hs (D_ne hx hy t))

def xIdx (k : Fin 21) : Fin 5 → Fin 8 := match k.1 with
  | 0 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 1 => ![⟨1, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩]
  | 2 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 3 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 4 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 5 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 6 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 7 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 8 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 9 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 10 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 11 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 12 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 13 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 14 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 15 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 16 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 17 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 18 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 19 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | _ => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
def yIdx (k : Fin 21) : Fin 5 → Fin 8 := match k.1 with
  | 0 => ![⟨5, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩]
  | 1 => ![⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨1, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 2 => ![⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨0, of_decide_eq_true rfl⟩]
  | 3 => ![⟨5, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨0, of_decide_eq_true rfl⟩]
  | 4 => ![⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨0, of_decide_eq_true rfl⟩]
  | 5 => ![⟨2, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨0, of_decide_eq_true rfl⟩]
  | 6 => ![⟨6, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨0, of_decide_eq_true rfl⟩]
  | 7 => ![⟨2, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨0, of_decide_eq_true rfl⟩]
  | 8 => ![⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨0, of_decide_eq_true rfl⟩]
  | 9 => ![⟨3, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨0, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩]
  | 10 => ![⟨2, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨0, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩]
  | 11 => ![⟨3, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩]
  | 12 => ![⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨0, of_decide_eq_true rfl⟩]
  | 13 => ![⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨0, of_decide_eq_true rfl⟩]
  | 14 => ![⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨0, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩]
  | 15 => ![⟨3, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨0, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩]
  | 16 => ![⟨6, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨0, of_decide_eq_true rfl⟩]
  | 17 => ![⟨5, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨0, of_decide_eq_true rfl⟩]
  | 18 => ![⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨0, of_decide_eq_true rfl⟩]
  | 19 => ![⟨5, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩]
  | _ => ![⟨5, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨0, of_decide_eq_true rfl⟩]
def zIdx (k : Fin 21) : Fin 5 → Fin 8 := match k.1 with
  | 0 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 1 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 2 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 3 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 4 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 5 => ![⟨1, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩]
  | 6 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 7 => ![⟨1, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩]
  | 8 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 9 => ![⟨0, of_decide_eq_true rfl⟩, ⟨2, of_decide_eq_true rfl⟩, ⟨3, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩]
  | 10 => ![⟨1, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩]
  | 11 => ![⟨1, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩]
  | 12 => ![⟨1, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩]
  | 13 => ![⟨1, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩]
  | 14 => ![⟨1, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩]
  | 15 => ![⟨1, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩]
  | 16 => ![⟨1, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩]
  | 17 => ![⟨1, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩]
  | 18 => ![⟨1, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩]
  | 19 => ![⟨1, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩]
  | _ => ![⟨1, of_decide_eq_true rfl⟩, ⟨4, of_decide_eq_true rfl⟩, ⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩]
def Xblk (x y : ℝ) (r : Fin 21) (i : Fin 5) : E := pt x y (xIdx r i)
def Yblk (x y : ℝ) (r : Fin 21) (i : Fin 5) : E := pt x y (yIdx r i)
def Zblk (x y : ℝ) (r : Fin 21) (i : Fin 5) : E := pt x y (zIdx r i)

private lemma col_mem_base {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (c : Fin 2) :
    (match c with
     | 0 => ![pt x y ⟨0, of_decide_eq_true rfl⟩, pt x y ⟨2, of_decide_eq_true rfl⟩, pt x y ⟨3, of_decide_eq_true rfl⟩, pt x y ⟨5, of_decide_eq_true rfl⟩, pt x y ⟨6, of_decide_eq_true rfl⟩]
     | 1 => ![pt x y ⟨1, of_decide_eq_true rfl⟩, pt x y ⟨4, of_decide_eq_true rfl⟩, pt x y ⟨5, of_decide_eq_true rfl⟩, pt x y ⟨6, of_decide_eq_true rfl⟩, pt x y ⟨7, of_decide_eq_true rfl⟩]) ∈ Slice5 (uVS x) (vVS y) := by
  fin_cases c
  · exact col_OCD_axis (uVS_pos hx) (uVS_lt_one hx) (vVS_pos hy) (vVS_lt_one hy) (vs_hx0 hx hy) (vs_hx1 hx hy) (vs_hy0 hx hy) (vs_hy1 hx hy)
  · exact col_MBE (uVS_pos hx) (uVS_lt_one hx) (vVS_pos hy) (vVS_lt_one hy) (vs_hx0 hx hy) (vs_hx1 hx hy) (vs_hy0 hx hy) (vs_hy1 hx hy)

private def baseCol (first : Bool) : Fin 5 → Fin 8 :=
  if first then ![0, 2, 3, 5, 6] else ![1, 4, 5, 6, 7]

private def firstCol (c : Fin 5 → Fin 8) : Bool := decide (∃ i, c i = 0)

private def place (c : Fin 5 → Fin 8) (i : Fin 5) : Fin 5 :=
  if firstCol c then ![0, 0, 1, 2, 0, 3, 4, 0] (c i)
  else ![0, 0, 0, 0, 1, 2, 3, 4] (c i)

private def GoodCol (c : Fin 5 → Fin 8) : Prop :=
  (∀ i j, place c i = place c j → i = j) ∧
  (∀ i, c i = baseCol (firstCol c) (place c i))

private instance (c : Fin 5 → Fin 8) : Decidable (GoodCol c) := by
  unfold GoodCol
  infer_instance

private lemma good_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {c : Fin 5 → Fin 8} (hc : GoodCol c) :
    (fun i => pt x y (c i)) ∈ Slice5 (uVS x) (vVS y) := by
  refine slice5_of_perm (pt x y) (baseCol (firstCol c)) c ?_ (place c) hc.1 hc.2
  cases firstCol c
  · convert col_mem_base hx hy 1 using 1
    ext i
    fin_cases i <;> rfl
  · convert col_mem_base hx hy 0 using 1
    ext i
    fin_cases i <;> rfl

private theorem Xblk_ok : ∀ r : Fin 21, GoodCol (xIdx r) := by decide +kernel
private lemma Xblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 21) :
    Xblk x y r ∈ Slice5 (uVS x) (vVS y) := good_mem hx hy (Xblk_ok r)

private theorem Yblk_ok : ∀ r : Fin 21, GoodCol (yIdx r) := by decide +kernel
private lemma Yblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 21) :
    Yblk x y r ∈ Slice5 (uVS x) (vVS y) := good_mem hx hy (Yblk_ok r)

private theorem Zblk_ok : ∀ r : Fin 21, GoodCol (zIdx r) := by decide +kernel
private lemma Zblk_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 21) :
    Zblk x y r ∈ Slice5 (uVS x) (vVS y) := good_mem hx hy (Zblk_ok r)

private theorem slot_perm_ok : ∀ (r : Fin 21) (i j : Fin 5), (match slot r i j with | none => true | some t => isPerm3 (triIdx t) (xIdx r i, yIdx r i, zIdx r j)) = true := by decide +kernel
private lemma det_slot_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (r : Fin 21) (i j : Fin 5) (t : Fin 43) (hs : slot r i j = some t) :
    det (Xblk x y r i) (Yblk x y r i) (Zblk x y r j) ≠ 0 := by
  have hp := slot_perm_ok r i j; rw [hs] at hp
  exact det_ne_of_isPerm3 (pt x y) hp (det_tri_ne hx hy t)
private lemma circ_slot_eq {x y : ℝ} (r : Fin 21) (i j : Fin 5) (t : Fin 43) (hs : slot r i j = some t) (F : E → E → ℝ) (hF : PathLaw F) :
    circulation F (Xblk x y r i) (Yblk x y r i) (Zblk x y r j) / det (Xblk x y r i) (Yblk x y r i) (Zblk x y r j) =
      circulation F (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 / det (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 := by
  have hp := slot_perm_ok r i j; rw [hs] at hp
  exact circ_div_det_of_isPerm3 (pt x y) hp F hF

def edgeArr (k : Fin 24) : Fin 8 × Fin 8 := match k.1 with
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
  | 21 => (⟨5, of_decide_eq_true rfl⟩, ⟨6, of_decide_eq_true rfl⟩)
  | 22 => (⟨5, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
  | _ => (⟨6, of_decide_eq_true rfl⟩, ⟨7, of_decide_eq_true rfl⟩)
def directEdge (u v : Fin 8) : Option (Fin 24) := match u.1, v.1 with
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
  | 5, 6 => some ⟨21, of_decide_eq_true rfl⟩
  | 5, 7 => some ⟨22, of_decide_eq_true rfl⟩
  | 6, 7 => some ⟨23, of_decide_eq_true rfl⟩
  | _, _ => none
def usedPair (u v : Fin 8) : Bool := match u.1, v.1 with
  | 0, 1 => true | 1, 0 => true
  | 0, 2 => true | 2, 0 => true
  | 0, 3 => true | 3, 0 => true
  | 0, 4 => true | 4, 0 => true
  | 0, 5 => true | 5, 0 => true
  | 0, 6 => true | 6, 0 => true
  | 0, 7 => true | 7, 0 => true
  | 1, 2 => true | 2, 1 => true
  | 1, 3 => true | 3, 1 => true
  | 1, 4 => true | 4, 1 => true
  | 1, 5 => true | 5, 1 => true
  | 1, 6 => true | 6, 1 => true
  | 2, 3 => true | 3, 2 => true
  | 2, 4 => true | 4, 2 => true
  | 2, 5 => true | 5, 2 => true
  | 2, 6 => true | 6, 2 => true
  | 2, 7 => true | 7, 2 => true
  | 3, 4 => true | 4, 3 => true
  | 3, 5 => true | 5, 3 => true
  | 3, 6 => true | 6, 3 => true
  | 3, 7 => true | 7, 3 => true
  | 4, 5 => true | 5, 4 => true
  | 4, 6 => true | 6, 4 => true
  | 5, 6 => true | 6, 5 => true
  | 5, 7 => true | 7, 5 => true
  | 6, 7 => true | 7, 6 => true
  | _, _ => false
def segInc (u v : Fin 8) (e : Fin 24) : ℤ :=
  match directEdge u v with
  | some e0 => if e = e0 then 1 else 0
  | none => match directEdge v u with
    | some e0 => if e = e0 then -1 else 0
    | none => match u.1, v.1 with
      | 0, 1 => (if e.1 = 2 then 1 else 0) + (if e.1 = 8 then -1 else 0)
      | 1, 0 => (if e.1 = 2 then -1 else 0) + (if e.1 = 8 then 1 else 0)
      | 0, 4 => (if e.1 = 3 then 1 else 0) + (if e.1 = 20 then -1 else 0)
      | 4, 0 => (if e.1 = 3 then -1 else 0) + (if e.1 = 20 then 1 else 0)
      | _, _ => 0
def edgeTerms (e : Fin 24) : List (Fin 43 × ℤ) := match e.1 with
  | 0 => [(⟨0, of_decide_eq_true rfl⟩, -1), (⟨4, of_decide_eq_true rfl⟩, 1), (⟨5, of_decide_eq_true rfl⟩, 1), (⟨6, of_decide_eq_true rfl⟩, -1), (⟨7, of_decide_eq_true rfl⟩, 1), (⟨8, of_decide_eq_true rfl⟩, 1)]
  | 1 => [(⟨1, of_decide_eq_true rfl⟩, -1), (⟨4, of_decide_eq_true rfl⟩, -1), (⟨9, of_decide_eq_true rfl⟩, 1), (⟨10, of_decide_eq_true rfl⟩, -1), (⟨11, of_decide_eq_true rfl⟩, 1), (⟨12, of_decide_eq_true rfl⟩, -1)]
  | 2 => [(⟨0, of_decide_eq_true rfl⟩, 1), (⟨1, of_decide_eq_true rfl⟩, 1), (⟨2, of_decide_eq_true rfl⟩, 1), (⟨3, of_decide_eq_true rfl⟩, 1), (⟨6, of_decide_eq_true rfl⟩, 1), (⟨10, of_decide_eq_true rfl⟩, 1), (⟨13, of_decide_eq_true rfl⟩, 1), (⟨14, of_decide_eq_true rfl⟩, 1), (⟨15, of_decide_eq_true rfl⟩, 1)]
  | 3 => [(⟨2, of_decide_eq_true rfl⟩, -1), (⟨3, of_decide_eq_true rfl⟩, -1), (⟨5, of_decide_eq_true rfl⟩, -1), (⟨7, of_decide_eq_true rfl⟩, -1), (⟨9, of_decide_eq_true rfl⟩, -1), (⟨11, of_decide_eq_true rfl⟩, -1), (⟨13, of_decide_eq_true rfl⟩, -1), (⟨14, of_decide_eq_true rfl⟩, -1), (⟨16, of_decide_eq_true rfl⟩, -1)]
  | 4 => [(⟨8, of_decide_eq_true rfl⟩, -1), (⟨12, of_decide_eq_true rfl⟩, 1), (⟨15, of_decide_eq_true rfl⟩, -1), (⟨16, of_decide_eq_true rfl⟩, 1)]
  | 5 => [(⟨0, of_decide_eq_true rfl⟩, 1), (⟨17, of_decide_eq_true rfl⟩, 1), (⟨18, of_decide_eq_true rfl⟩, 1), (⟨19, of_decide_eq_true rfl⟩, 1), (⟨20, of_decide_eq_true rfl⟩, 1)]
  | 6 => [(⟨1, of_decide_eq_true rfl⟩, 1), (⟨17, of_decide_eq_true rfl⟩, -1), (⟨21, of_decide_eq_true rfl⟩, 1), (⟨22, of_decide_eq_true rfl⟩, 1), (⟨23, of_decide_eq_true rfl⟩, 1)]
  | 7 => [(⟨2, of_decide_eq_true rfl⟩, 1), (⟨18, of_decide_eq_true rfl⟩, -1), (⟨21, of_decide_eq_true rfl⟩, -1), (⟨24, of_decide_eq_true rfl⟩, 1), (⟨25, of_decide_eq_true rfl⟩, 1)]
  | 8 => [(⟨0, of_decide_eq_true rfl⟩, -1), (⟨1, of_decide_eq_true rfl⟩, -1), (⟨2, of_decide_eq_true rfl⟩, -1), (⟨3, of_decide_eq_true rfl⟩, -1), (⟨19, of_decide_eq_true rfl⟩, -1), (⟨22, of_decide_eq_true rfl⟩, -1), (⟨24, of_decide_eq_true rfl⟩, -1), (⟨26, of_decide_eq_true rfl⟩, -1)]
  | 9 => [(⟨3, of_decide_eq_true rfl⟩, 1), (⟨20, of_decide_eq_true rfl⟩, -1), (⟨23, of_decide_eq_true rfl⟩, -1), (⟨25, of_decide_eq_true rfl⟩, -1), (⟨26, of_decide_eq_true rfl⟩, 1)]
  | 10 => [(⟨4, of_decide_eq_true rfl⟩, 1), (⟨17, of_decide_eq_true rfl⟩, 1), (⟨27, of_decide_eq_true rfl⟩, 1), (⟨28, of_decide_eq_true rfl⟩, 1), (⟨29, of_decide_eq_true rfl⟩, 1), (⟨30, of_decide_eq_true rfl⟩, 1)]
  | 11 => [(⟨5, of_decide_eq_true rfl⟩, 1), (⟨18, of_decide_eq_true rfl⟩, 1), (⟨27, of_decide_eq_true rfl⟩, -1), (⟨31, of_decide_eq_true rfl⟩, 1), (⟨32, of_decide_eq_true rfl⟩, 1)]
  | 12 => [(⟨6, of_decide_eq_true rfl⟩, -1), (⟨19, of_decide_eq_true rfl⟩, 1), (⟨28, of_decide_eq_true rfl⟩, -1), (⟨31, of_decide_eq_true rfl⟩, -1), (⟨33, of_decide_eq_true rfl⟩, -1), (⟨34, of_decide_eq_true rfl⟩, -1)]
  | 13 => [(⟨7, of_decide_eq_true rfl⟩, 1), (⟨20, of_decide_eq_true rfl⟩, 1), (⟨29, of_decide_eq_true rfl⟩, -1), (⟨32, of_decide_eq_true rfl⟩, -1), (⟨33, of_decide_eq_true rfl⟩, 1), (⟨35, of_decide_eq_true rfl⟩, 1)]
  | 14 => [(⟨8, of_decide_eq_true rfl⟩, 1), (⟨30, of_decide_eq_true rfl⟩, -1), (⟨34, of_decide_eq_true rfl⟩, 1), (⟨35, of_decide_eq_true rfl⟩, -1)]
  | 15 => [(⟨9, of_decide_eq_true rfl⟩, 1), (⟨21, of_decide_eq_true rfl⟩, 1), (⟨27, of_decide_eq_true rfl⟩, 1), (⟨36, of_decide_eq_true rfl⟩, 1), (⟨37, of_decide_eq_true rfl⟩, 1)]
  | 16 => [(⟨10, of_decide_eq_true rfl⟩, -1), (⟨22, of_decide_eq_true rfl⟩, 1), (⟨28, of_decide_eq_true rfl⟩, 1), (⟨36, of_decide_eq_true rfl⟩, -1), (⟨38, of_decide_eq_true rfl⟩, -1), (⟨39, of_decide_eq_true rfl⟩, -1)]
  | 17 => [(⟨11, of_decide_eq_true rfl⟩, 1), (⟨23, of_decide_eq_true rfl⟩, 1), (⟨29, of_decide_eq_true rfl⟩, 1), (⟨37, of_decide_eq_true rfl⟩, -1), (⟨38, of_decide_eq_true rfl⟩, 1), (⟨40, of_decide_eq_true rfl⟩, 1)]
  | 18 => [(⟨12, of_decide_eq_true rfl⟩, -1), (⟨30, of_decide_eq_true rfl⟩, 1), (⟨39, of_decide_eq_true rfl⟩, 1), (⟨40, of_decide_eq_true rfl⟩, -1)]
  | 19 => [(⟨13, of_decide_eq_true rfl⟩, -1), (⟨24, of_decide_eq_true rfl⟩, 1), (⟨31, of_decide_eq_true rfl⟩, 1), (⟨36, of_decide_eq_true rfl⟩, 1), (⟨41, of_decide_eq_true rfl⟩, -1)]
  | 20 => [(⟨2, of_decide_eq_true rfl⟩, 1), (⟨5, of_decide_eq_true rfl⟩, 1), (⟨9, of_decide_eq_true rfl⟩, 1), (⟨13, of_decide_eq_true rfl⟩, 1), (⟨25, of_decide_eq_true rfl⟩, 1), (⟨32, of_decide_eq_true rfl⟩, 1), (⟨37, of_decide_eq_true rfl⟩, 1), (⟨41, of_decide_eq_true rfl⟩, 1)]
  | 21 => [(⟨14, of_decide_eq_true rfl⟩, 1), (⟨26, of_decide_eq_true rfl⟩, -1), (⟨33, of_decide_eq_true rfl⟩, -1), (⟨38, of_decide_eq_true rfl⟩, -1), (⟨41, of_decide_eq_true rfl⟩, -1), (⟨42, of_decide_eq_true rfl⟩, 1)]
  | 22 => [(⟨15, of_decide_eq_true rfl⟩, 1), (⟨34, of_decide_eq_true rfl⟩, -1), (⟨39, of_decide_eq_true rfl⟩, -1), (⟨42, of_decide_eq_true rfl⟩, -1)]
  | _ => [(⟨16, of_decide_eq_true rfl⟩, -1), (⟨35, of_decide_eq_true rfl⟩, 1), (⟨40, of_decide_eq_true rfl⟩, 1), (⟨42, of_decide_eq_true rfl⟩, 1)]
def bDir (e : Fin 24) : ℤ := match e.1 with
  | 2 => 5
  | 3 => -5
  | 5 => 5
  | 8 => -5
  | 10 => 5
  | 15 => 5
  | 20 => 5
  | _ => 0
def bdryList : List (Fin 24 × ℤ) := [(⟨2, of_decide_eq_true rfl⟩, 5), (⟨3, of_decide_eq_true rfl⟩, -5), (⟨5, of_decide_eq_true rfl⟩, 5), (⟨8, of_decide_eq_true rfl⟩, -5), (⟨10, of_decide_eq_true rfl⟩, 5), (⟨15, of_decide_eq_true rfl⟩, 5), (⟨20, of_decide_eq_true rfl⟩, 5)]

private theorem used_sym : ∀ u v : Fin 8, usedPair v u = usedPair u v := by decide +kernel
private theorem used_tri : ∀ t : Fin 43, usedPair (triIdx t).1 (triIdx t).2.1 = true ∧ usedPair (triIdx t).2.1 (triIdx t).2.2 = true ∧ usedPair (triIdx t).2.2 (triIdx t).1 = true := by decide +kernel
private theorem seg_diag : ∀ (u : Fin 8) (e : Fin 24), segInc u u e = 0 := by decide +kernel
private theorem seg_skew : ∀ (u v : Fin 8) (e : Fin 24), segInc v u e = -segInc u v e := by decide +kernel
private theorem direct_ok : ∀ (u v : Fin 8), (match directEdge u v with | none => true | some e0 => decide (edgeArr e0 = (u, v))) = true := by decide +kernel
private theorem tri_inc_ok : ∀ (t : Fin 43) (e : Fin 24), listWeight (edgeTerms e) t = sgn t * (segInc (triIdx t).1 (triIdx t).2.1 e + segInc (triIdx t).2.1 (triIdx t).2.2 e + segInc (triIdx t).2.2 (triIdx t).1 e) := by decide +kernel
private theorem bdry_list_ok : ∀ e : Fin 24, bDir e = listWeight bdryList e := by decide +kernel

set_option linter.unusedSimpArgs false in
private lemma edge_val_0 (x y : ℝ) :
    ((edgeTerms ⟨0, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨0, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_0 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_1 (x y : ℝ) :
    ((edgeTerms ⟨1, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨1, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_1 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_2 (x y : ℝ) :
    ((edgeTerms ⟨2, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨2, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_2 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_3 (x y : ℝ) :
    ((edgeTerms ⟨3, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨3, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_3 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_4 (x y : ℝ) :
    ((edgeTerms ⟨4, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨4, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_4 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_5 (x y : ℝ) :
    ((edgeTerms ⟨5, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨5, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_5 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_6 (x y : ℝ) :
    ((edgeTerms ⟨6, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨6, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_6 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_7 (x y : ℝ) :
    ((edgeTerms ⟨7, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨7, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_7 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_8 (x y : ℝ) :
    ((edgeTerms ⟨8, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨8, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_8 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_9 (x y : ℝ) :
    ((edgeTerms ⟨9, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨9, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_9 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_10 (x y : ℝ) :
    ((edgeTerms ⟨10, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨10, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_10 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_11 (x y : ℝ) :
    ((edgeTerms ⟨11, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨11, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_11 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_12 (x y : ℝ) :
    ((edgeTerms ⟨12, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨12, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_12 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_13 (x y : ℝ) :
    ((edgeTerms ⟨13, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨13, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_13 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_14 (x y : ℝ) :
    ((edgeTerms ⟨14, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨14, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_14 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_15 (x y : ℝ) :
    ((edgeTerms ⟨15, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨15, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_15 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_16 (x y : ℝ) :
    ((edgeTerms ⟨16, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨16, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_16 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_17 (x y : ℝ) :
    ((edgeTerms ⟨17, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨17, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_17 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_18 (x y : ℝ) :
    ((edgeTerms ⟨18, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨18, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_18 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_19 (x y : ℝ) :
    ((edgeTerms ⟨19, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨19, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_19 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_20 (x y : ℝ) :
    ((edgeTerms ⟨20, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨20, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_20 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_21 (x y : ℝ) :
    ((edgeTerms ⟨21, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨21, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_21 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_22 (x y : ℝ) :
    ((edgeTerms ⟨22, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨22, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_22 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]
set_option linter.unusedSimpArgs false in
private lemma edge_val_23 (x y : ℝ) :
    ((edgeTerms ⟨23, of_decide_eq_true rfl⟩).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir ⟨23, of_decide_eq_true rfl⟩ : ℝ) * val x y WPoly := by
  have h := Bi.verified _ _ edge_ok_23 x y
  have hval_nil : val x y [] = 0 := rfl
  rw [val_sumPoly] at h; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, val_scalePoly, val_negPoly, hval_nil, add_zero, Int.cast_ofNat, Int.cast_neg] at h
  simp only [edgeTerms, bDir, CPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, one_mul, neg_one_mul, zero_mul]
  linarith only [h]

set_option linter.unusedSimpArgs false in
private lemma edge_balance {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (F : E → E → ℝ) (hF : PathLaw F) :
    ∑ t : Fin 43, (sgn t : ℝ) * val x y (CPoly t) * circulation F (triPts x y t).1 (triPts x y t).2.1 (triPts x y t).2.2 =
      (5 : ℝ) * val x y WPoly * boundary F O (B 1) (C 1 (uVS x)) (D 1 (vVS y)) (E₀ 1) := by
  have hskew : ∀ a b, F b a = -F a b := fun a b => by linarith only [hF.1 a b]
  have hval_nil : val x y [] = 0 := rfl
  have hx0 := vs_hx0 hx hy; have hx1 := vs_hx1 hx hy
  have hy0 := vs_hy0 hx hy; have hy1 := vs_hy1 hx hy
  have h5_seg : pt x y 5 ∈ segment ℝ (pt x y 0) (pt x y 1) := by
    refine ⟨1 - (sx (uVS x) (vVS y) - 1 - vVS y), sx (uVS x) (vVS y) - 1 - vVS y, by linarith, by linarith, by ring, ?_⟩
    ext j; fin_cases j <;> simp [pt, O, B, xy, PiLp.add_apply, PiLp.smul_apply]
  have h6_seg : pt x y 6 ∈ segment ℝ (pt x y 0) (pt x y 4) := by
    refine ⟨1 - (sy (uVS x) (vVS y) - 1 - uVS x), sy (uVS x) (vVS y) - 1 - uVS x, by linarith, by linarith, by ring, ?_⟩
    ext j; fin_cases j <;> simp [pt, O, E₀, xy, PiLp.add_apply, PiLp.smul_apply]
  have h051 := hF.2 (pt x y 0) (pt x y 1) (pt x y 5) h5_seg
  have h064 := hF.2 (pt x y 0) (pt x y 4) (pt x y 6) h6_seg
  let edgeF : Fin 24 → ℝ := fun e => F (pt x y (edgeArr e).1) (pt x y (edgeArr e).2)
  have hseg : ∀ u v : Fin 8, usedPair u v = true → F (pt x y u) (pt x y v) = ∑ e : Fin 24, (segInc u v e : ℝ) * edgeF e := by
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
        have s1 := hskew (pt x y 1) (pt x y 5); dsimp only [pt] at h051 s1 ⊢; linarith! only [h051, s1]
      · rw [sum_eq_list_sum edgeF (segInc ⟨0, of_decide_eq_true rfl⟩ ⟨4, of_decide_eq_true rfl⟩) [(⟨3, of_decide_eq_true rfl⟩, 1), (⟨20, of_decide_eq_true rfl⟩, -1)] (by decide +kernel)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeF, edgeArr, add_zero, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
        have s1 := hskew (pt x y 4) (pt x y 6); dsimp only [pt] at h064 s1 ⊢; linarith! only [h064, s1]
  have hedge : ∀ e : Fin 24, ((edgeTerms e).map fun p => (p.2 : ℝ) * val x y (CPoly p.1)).sum = (bDir e : ℝ) * val x y WPoly := by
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
  have hbdry : ∑ e : Fin 24, (bDir e : ℝ) * edgeF e = (5 : ℝ) * boundary F (pt x y 0) (pt x y 1) (pt x y 2) (pt x y 3) (pt x y 4) := by
    rw [sum_eq_list_sum edgeF bDir bdryList bdry_list_ok]
    simp only [bdryList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, edgeF, edgeArr, boundary, add_zero, Int.cast_ofNat, Int.cast_neg]
    have s40 := hskew (pt x y 0) (pt x y 4); have s15 := hskew (pt x y 1) (pt x y 5); have s46 := hskew (pt x y 4) (pt x y 6)
    dsimp only [pt] at h051 h064 s40 s15 s46 ⊢; linarith! only [h051, h064, s40, s15, s46]
  change ∑ t : Fin 43, (sgn t : ℝ) * val x y (CPoly t) * circulation F (pt x y (triIdx t).1) (pt x y (triIdx t).2.1) (pt x y (triIdx t).2.2) =
    (5 : ℝ) * val x y WPoly * boundary F (pt x y 0) (pt x y 1) (pt x y 2) (pt x y 3) (pt x y 4)
  exact edge_balance_fast (pt x y) triIdx sgn CPoly WPoly edgeF _ segInc usedPair edgeTerms bDir F used_tri hseg tri_inc_ok hedge hbdry

theorem vstar_open {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Published (Skew.beveled 1 (uVS x) (vVS y)) 5 := by
  have hsz := bevel_size (uVS_pos hx) (uVS_lt_one hx) (vVS_pos hy) (vVS_lt_one hy)
  exact published_of_shared hsz.pent hsz.order.cycle hx.le hy.le (gScaleVS_pos hx hy)
    (Xblk x y) (Yblk x y) (Zblk x y) (Xblk_mem hx hy) (Yblk_mem hx hy) (Zblk_mem hx hy)
    MPoly TrPoly M_nn M_row M_col (triPts x y) sgn sgn_pm DPoly CPoly
    (det_tri hx hy) (D_ne hx hy) slot slot_none_zero (det_slot_ne hx hy)
    circ_slot_eq agg_ok WPoly (val_pos_of_anyPos hx hy WPoly W_nn W_pos_b) (edge_balance hx hy)

theorem five_vstar_open {u v : ℝ} (hu_lo : 1 / 5 < u) (hu_hi : u < 1 / 4) (hv_lo : 1 / 5 < v) (hv_hi : v < 1 / 4) :
    Published (Skew.beveled 1 u v) 5 := by
  let x : ℝ := (20 * u - 4) / (5 - 20 * u)
  have hx : 0 < x := div_pos (by linarith) (by linarith)
  let y : ℝ := (20 * v - 4) / (5 - 20 * v)
  have hy : 0 < y := div_pos (by linarith) (by linarith)
  have hu_eq : uVS x = u := by
    have h1 : 5 - 20 * u ≠ 0 := by linarith
    have h1x : 20 * (1 + x) ≠ 0 := by positivity
    have hx_mul : x * (5 - 20 * u) = 20 * u - 4 := by dsimp [x]; field_simp [h1]
    unfold uVS; rw [div_eq_iff h1x]
    calc 4 + 5 * x = 20 * u + (5 * x - (20 * u - 4)) := by ring
      _ = 20 * u + (5 * x - x * (5 - 20 * u)) := by rw [← hx_mul]
      _ = u * (20 * (1 + x)) := by ring
  have hv_eq : vVS y = v := by
    have h1 : 5 - 20 * v ≠ 0 := by linarith
    have h1y : 20 * (1 + y) ≠ 0 := by positivity
    have hy_mul : y * (5 - 20 * v) = 20 * v - 4 := by dsimp [y]; field_simp [h1]
    unfold vVS; rw [div_eq_iff h1y]
    calc 4 + 5 * y = 20 * v + (5 * y - (20 * v - 4)) := by ring
      _ = 20 * v + (5 * y - y * (5 - 20 * v)) := by rw [← hy_mul]
      _ = v * (20 * (1 + y)) := by ring
  simpa [hu_eq, hv_eq] using vstar_open hx hy

/-- Five-copy complete mixability on the entire closed box `[1/5, 1/4]²`! -/
theorem five_vstar {u v : ℝ} (hu_lo : 1 / 5 ≤ u) (hu_hi : u ≤ 1 / 4) (hv_lo : 1 / 5 ≤ v) (hv_hi : v ≤ 1 / 4) :
    Published (Skew.beveled 1 u v) 5 := by
  let S : Set (ℝ × ℝ) := {p | 1 / 5 < p.1 ∧ p.1 < 1 / 4 ∧ 1 / 5 < p.2 ∧ p.2 < 1 / 4}
  refine bevel_closure (S := S) (fun p hp => ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2.1],
    by linarith [hp.2.2.2], five_vstar_open hp.1 hp.2.1 hp.2.2.1 hp.2.2.2⟩) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := min (ε / 2) (1 / 2)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht1 : t ≤ 1 / 2 := min_le_right _ _
  let u' : ℝ := (1 - t) * u + t * (9 / 40)
  let v' : ℝ := (1 - t) * v + t * (9 / 40)
  refine ⟨(u', v'), ⟨by dsimp [u']; nlinarith only [hu_lo, ht, ht1], by dsimp [u']; nlinarith only [hu_hi, ht, ht1],
    by dsimp [v']; nlinarith only [hv_lo, ht, ht1], by dsimp [v']; nlinarith only [hv_hi, ht, ht1]⟩, ?_⟩
  rw [dist_comm, Prod.dist_eq, max_lt_iff]; dsimp only
  constructor
  · rw [Real.dist_eq]; dsimp [u']
    have hdiff : (1 - t) * u + t * (9 / 40) - u = t * (9 / 40 - u) := by ring
    rw [hdiff, abs_mul, abs_of_pos ht]
    have hab : |9 / 40 - u| ≤ 1 / 40 := by rw [abs_le]; constructor <;> linarith
    have hte : t ≤ ε / 2 := min_le_left _ _
    nlinarith only [ht, hab, hte]
  · rw [Real.dist_eq]; dsimp [v']
    have hdiff : (1 - t) * v + t * (9 / 40) - v = t * (9 / 40 - v) := by ring
    rw [hdiff, abs_mul, abs_of_pos ht]
    have hab : |9 / 40 - v| ≤ 1 / 40 := by rw [abs_le]; constructor <;> linarith
    have hte : t ≤ ε / 2 := min_le_left _ _
    nlinarith only [ht, hab, hte]

end PentMix.Table.Param.SkewFiveVStar
