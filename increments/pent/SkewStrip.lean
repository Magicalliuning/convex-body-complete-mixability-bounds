import SkewCutRange

/-! An open rational chart for the narrow low-centroid range. -/
noncomputable section
open Set
namespace PentMix.Table.Param.SkewStrip
open PentMix.Table.Param.SkewOut PentMix.Table.Param.SkewFive
open PentMix.Table.Param.SkewCutRange

variable {u v s x y : ℝ}

theorem strip_floor (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hu' : 6 / 25 ≤ u) : 49 / 25 < sx u v := by
  have hD := denUV_pos hu.1 hu.2 hv.1 hv.2
  have e : 75 * denUV u v * (sx u v - 49 / 25) =
      (1-v)*(103+125*v)*u + 125*v^2 - 22*v - 22 := by
    unfold sx fx
    field_simp [hD.ne']
    unfold denUV
    ring
  have hA : 0 < (1-v)*(103+125*v) := mul_pos (sub_pos.mpr hv.2) (by linarith [hv.1])
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (show 0 ≤ 75 * denUV u v by positivity)
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left hu' hA.le,sq_nonneg (v-1/10),hv.1]

def high (s v : ℝ) := (1-v)*(5*(1+v)-(3*s-5))

def low (s v : ℝ) := (3*s-5)*(1+v)-5*v^2

def inverse (s v : ℝ) := low s v / high s v

theorem high_pos (hs : s < 2) (hv : v ∈ Ioo (0:ℝ) (1/5)) : 0 < high s v :=
  mul_pos (by linarith [hv.2]) (by linarith [hv.1])

theorem inverse_mem (hs : s ∈ Ioo (49/25:ℝ) 2) (hv : v ∈ Ioo (0:ℝ) (1/5)) :
    inverse s v ∈ Ioo v 1 := by
  have hd := high_pos hs.2 hv
  rw [mem_Ioo,inverse,lt_div_iff₀ hd,div_lt_iff₀ hd]
  constructor
  · have hq : 0 < 1+2*v-v^2 := by nlinarith [hv.1,hv.2]
    have ht : 0 < 527/125 + v*(122/25 - 5*v) :=
      add_pos (by norm_num) (mul_pos hv.1 (by linarith [hv.2]))
    unfold high low
    linarith only [mul_pos (sub_pos.mpr hs.1) hq,mul_pos (sub_pos.mpr hv.2) ht]
  · unfold high low
    linarith only [hs.2]

theorem sx_identity (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (s : ℝ) :
    3 * denUV u v * (sx u v - s) = high s v * u - low s v := by
  have hD := denUV_pos hu.1 hu.2 hv.1 hv.2
  unfold sx fx
  field_simp [hD.ne']
  unfold denUV high low
  ring

theorem sx_inverse (hs : s ∈ Ioo (49/25:ℝ) 2) (hv : v ∈ Ioo (0:ℝ) (1/5)) :
    sx (inverse s v) v = s := by
  have hm := inverse_mem hs hv
  have hu : inverse s v ∈ Ioo (0:ℝ) 1 := ⟨hv.1.trans hm.1,hm.2⟩
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1, by linarith [hv.2]⟩
  have he := sx_identity hu hv' s
  have hzero : high s v * inverse s v - low s v = 0 := by
    rw [inverse,mul_div_cancel₀ _ (high_pos hs.2 hv).ne',sub_self]
  rw [hzero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (mul_pos (by norm_num) (denUV_pos hu.1 hu.2 hv'.1 hv'.2)).ne')

def stripS (x : ℝ) := (49+50*x)/(25*(1+x))
def stripV (y : ℝ) := y/(5*(1+y))
def stripU (x y : ℝ) := inverse (stripS x) (stripV y)

theorem stripS_mem (hx : 0 < x) : stripS x ∈ Ioo (49/25:ℝ) 2 := by
  rw [stripS,mem_Ioo,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith

theorem stripV_mem (hy : 0 < y) : stripV y ∈ Ioo (0:ℝ) (1/5) := by
  rw [stripV,mem_Ioo,div_lt_iff₀ (by positivity)]
  exact ⟨by positivity, by linarith⟩

theorem stripU_mem (hx : 0 < x) (hy : 0 < y) : stripU x y ∈ Ioo (stripV y) 1 :=
  inverse_mem (stripS_mem hx) (stripV_mem hy)

theorem strip_sx (hx : 0 < x) (hy : 0 < y) : sx (stripU x y) (stripV y) = stripS x :=
  sx_inverse (stripS_mem hx) (stripV_mem hy)

theorem parametrizes (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) (1/5))
    (hs : sx u v ∈ Ioo (49/25:ℝ) 2) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ stripU x y = u ∧ stripV y = v := by
  let x := (25*sx u v-49)/(50-25*sx u v)
  let y := 5*v/(1-5*v)
  have hx : 0 < x := div_pos (by linarith [hs.1]) (by linarith [hs.2])
  have hy : 0 < y := div_pos (by linarith [hv.1]) (by linarith [hv.2])
  have hS : stripS x = sx u v := by
    have hm : x*(50-25*sx u v) = 25*sx u v-49 :=
      div_mul_cancel₀ _ (by linarith [hs.2])
    rw [stripS,div_eq_iff (by positivity)]
    linear_combination hm
  have hV : stripV y = v := by
    have hm : y*(1-5*v) = 5*v := div_mul_cancel₀ _ (by linarith [hv.2])
    rw [stripV,div_eq_iff (by positivity)]
    linear_combination hm
  refine ⟨x,y,hx,hy,?_,hV⟩
  rw [stripU,hS,hV,inverse,div_eq_iff (high_pos hs.2 hv).ne']
  have he := sx_identity hu ⟨hv.1, by linarith [hv.2]⟩ (sx u v)
  rw [sub_self,mul_zero] at he
  linarith only [he]

end PentMix.Table.Param.SkewStrip
