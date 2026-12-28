import Simplex
import Golden

/-! Convex support of the axial triples and the full triangle inequalities. -/
noncomputable section
open Set
namespace RegularMix.P5

def band (x y z : ℝ) : Prop :=
  (1-t)*(y-z) ≤ 1-x ∧ (1-t)*(z-y) ≤ 1-x

structure Good (x y z : ℝ) : Prop where
  ix : x ∈ Icc (0:ℝ) 1
  iy : y ∈ Icc (0:ℝ) 1
  iz : z ∈ Icc (0:ℝ) 1
  sum : x+y+z = 3*m
  bx : band x y z
  by' : band y z x
  bz : band z x y

variable {x y z x' y' z' : ℝ}

lemma Good.rot (h : Good x y z) : Good y z x :=
  ⟨h.iy, h.iz, h.ix, by linarith only [h.sum], h.by', h.bz, h.bx⟩

lemma Good.swap (h : Good x y z) : Good x z y :=
  ⟨h.ix, h.iz, h.iy, by linarith only [h.sum], h.bx.symm, h.bz.symm, h.by'.symm⟩

lemma Good.first : Good 1 a a := by
  have ha : a < 1 := a_lt_t.trans t_lt
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨a_pos.le, ha.le⟩
  refine ⟨⟨zero_le_one, le_rfl⟩, ha', ha', by linarith only [row_sum₁], ?_, ?_, ?_⟩
  · simp [band]
  all_goals
    unfold band
    constructor <;> nlinarith only [ha, mul_pos t_pos (sub_pos.mpr ha),
        mul_pos (sub_pos.mpr t_lt) (sub_pos.mpr ha)]

lemma Good.second : Good 0 t c := by
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨t_pos.le, t_lt.le⟩
  have hc : c ∈ Icc (0:ℝ) 1 := ⟨c_pos.le, c_lt.le⟩
  have bound (x y z : ℝ) (hx : x ≤ c) (hy : y ≤ c) (hz : 0 ≤ z) :
      (1-t)*(y-z) ≤ 1-x :=
    calc
      _ ≤ (1-t)*c := mul_le_mul_of_nonneg_left (by linarith only [hy, hz])
        (sub_nonneg.mpr t_lt.le)
      _ = 1-c := band_bound
      _ ≤ _ := by linarith only [hx]
  refine ⟨⟨le_rfl, zero_le_one⟩, ht, hc, by linarith only [row_sum₂], ?_, ?_, ?_⟩
  all_goals
    constructor <;> apply bound <;> linarith only [c_pos, t_pos, t_lt_c]

private lemma seg_band {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (h : (1-t)*(y-z) ≤ 1-x) (h' : (1-t)*(y'-z') ≤ 1-x') :
    (1-t)*(seg y y' s - seg z z' s) ≤ 1-seg x x' s := by
  unfold seg
  have h₁ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs.2)
  have h₂ := mul_le_mul_of_nonneg_left h' hs.1
  linear_combination h₁ + h₂

lemma Good.segment (h : Good x y z) (h' : Good x' y' z') {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) : Good (seg x x' s) (seg y y' s) (seg z z' s) := by
  refine ⟨seg_in h.ix h'.ix hs, seg_in h.iy h'.iy hs, seg_in h.iz h'.iz hs, ?_,
    ⟨seg_band hs h.bx.1 h'.bx.1, seg_band hs h.bx.2 h'.bx.2⟩,
    ⟨seg_band hs h.by'.1 h'.by'.1, seg_band hs h.by'.2 h'.by'.2⟩,
    ⟨seg_band hs h.bz.1 h'.bz.1, seg_band hs h.bz.2 h'.bz.2⟩⟩
  unfold seg
  linear_combination (1-s)*h.sum + s*h'.sum

lemma Good.diff (h : Good x y z) (hx : c < x) : width y ≤ width z + width x := by
  have hsum : y+z < t := by linarith only [h.sum, row_sum₂, hx]
  rw [width_left (show y ≤ t by linarith only [hsum, h.iz.1]),
      width_left (show z ≤ t by linarith only [hsum, h.iy.1]),
      width_right (t_lt_c.trans hx).le]
  have hb : y-z ≤ (2+t)*(1-x) := by
    have hh := mul_le_mul_of_nonneg_left h.bx.1 (show 0 ≤ 2+t by linarith [t_pos])
    rwa [← mul_assoc, inv_t_sq, one_mul] at hh
  have hw : 0 ≤ (2+t)*(1-x) :=
    mul_nonneg (by linarith [t_pos]) (sub_nonneg.mpr h.ix.2)
  nlinarith only [mul_le_mul_of_nonneg_left hb t_pos.le,
    mul_le_mul_of_nonneg_right t_lt.le hw]

lemma Good.triangle (h : Good x y z) : width x ≤ width y + width z := by
  by_cases hy : c < y
  · rw [add_comm (width y)]
    exact h.rot.swap.diff hy
  by_cases hz : c < z
  · exact h.rot.rot.diff hz
  linarith only [width_lower h.iy.1 (le_of_not_gt hy), width_lower h.iz.1 (le_of_not_gt hz),
    t_bounds.1, width_le x]

theorem table_test {f : ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ x y z, Good x y z → 0 ≤ f x + f y + f z)
    {x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (h₀ : Good x₀ y₀ z₀) (h₁ : Good x₁ y₁ z₁) (h₂ : Good x₂ y₂ z₂)
    (dx : x₀ ≠ x₁) (dy : y₀ ≠ y₁) (dz : z₀ ≠ z₁) :
    0 ≤ tri f x₀ x₁ x₂ + tri f y₀ y₁ y₂ + tri f z₀ z₁ z₂ := by
  apply triangle_test hf dx dy dz
  intro s hs u hu
  exact hp _ _ _ ((h₀.segment h₂ hs).segment (h₁.segment h₂ hs) hu)

end RegularMix.P5
