import PentagonBary

/-! The signed crossing count of the vertical line through a test point.
At a corner on the line, the half-open convention assigns the crossing
to only one subedge.  No polygon boundary integral is assumed. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table

def sign (r : ℝ) : ℝ := if 0 < r then 1 else if r < 0 then -1 else 0

lemma sign_neg (r : ℝ) : sign (-r) = -sign r := by
  rcases lt_trichotomy r 0 with h|h|h
  · simp [sign, h, h.not_gt, neg_pos.mpr h]
  · simp [h,sign]
  · simp [sign, h, h.not_gt, neg_neg_of_pos h]

lemma sign_scale (r t : ℝ) (ht : 0 < t) : sign (t*r) = sign r := by
  rcases lt_trichotomy r 0 with h|h|h
  · have g := mul_neg_of_pos_of_neg ht h
    simp [sign,g,g.not_gt,h,h.not_gt]
  · simp [h,sign]
  · simp [sign,mul_pos ht h,h]

def turn (a b r : ℝ) : ℝ := if a < 0 ↔ b < 0 then 0 else sign r

private lemma turn_flip (r : ℝ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    turn (-a) (-b) r = turn a b r := by
  rcases lt_or_gt_of_ne ha with ha|ha <;> rcases lt_or_gt_of_ne hb with hb|hb <;>
    simp [turn,ha,hb,ha.not_gt,hb.not_gt]

private lemma turn_div (a b r : ℝ) {d : ℝ} (hd : d ≠ 0) :
    sign d * turn a b r = turn a b (r/d) := by
  unfold turn
  split
  · exact mul_zero _
  · rcases lt_or_gt_of_ne hd with h|h
    · rw [show r/d = (-d)⁻¹ * (-r) by rw [inv_neg, neg_mul_neg, mul_comm]; exact (div_eq_mul_inv r d).symm,
        sign_scale _ _ (inv_pos.mpr (neg_pos.mpr h)), sign_neg]
      rw [show sign d = -1 by simp [sign,h,h.not_gt], neg_one_mul]
    · rw [div_eq_inv_mul, sign_scale _ _ (inv_pos.mpr h)]
      simp [sign,h]

def hit (u v w : ℝ) : ℝ := if 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w then 2 else 0

private lemma tri_pair {a b c u v w : ℝ} (ha : a ≠ 0) (hb : 0 < b) (hc : 0 < c)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hs : u+v+w=1) (he : a*u+b*v+c*w=0) :
    turn b c u + turn c a v + turn a b w = hit u v w := by
  rcases lt_or_gt_of_ne ha with ha|ha
  · have hpos : 0 < v → 0 < w → 0 < u := by
      intro hp hq
      by_contra! hu'
      linarith only [he, mul_nonneg_of_nonpos_of_nonpos ha.le hu', mul_pos hb hp, mul_pos hc hq]
    have hneg : v < 0 → w < 0 → False := by
      intro hp hq
      have hu' : 0 < u := by linarith
      linarith only [he,mul_neg_of_neg_of_pos ha hu',mul_neg_of_pos_of_neg hb hp,
        mul_neg_of_pos_of_neg hc hq]
    simp only [turn, hb.not_gt,hc.not_gt,ha, iff_self,↓reduceIte,iff_false,
      not_true_eq_false, false_iff, zero_add]
    rcases lt_or_gt_of_ne hv with hv|hv <;> rcases lt_or_gt_of_ne hw with hw|hw
    · exact (hneg hv hw).elim
    · simp [sign,hit,hv,hv.not_gt,hv.not_ge,hw]
    · simp [sign,hit,hv,hw,hw.not_gt,hw.not_ge]
    · norm_num [sign,hit,hv,hw,hv.le,hw.le,(hpos hv hw).le]
  · have h : ¬ (0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w) := by
      rintro ⟨h₁,h₂,h₃⟩
      linarith only [he, mul_pos ha (lt_of_le_of_ne h₁ hu.symm), mul_nonneg hb.le h₂,
        mul_nonneg hc.le h₃]
    simp [turn,hit,h,hb.not_gt,hc.not_gt,ha.not_gt]

private lemma tri_pair_any {a b c u v w : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hs : u+v+w=1) (he : a*u+b*v+c*w=0) (h : b < 0 ↔ c < 0) :
    turn b c u + turn c a v + turn a b w = hit u v w := by
  rcases lt_or_gt_of_ne hb with hb' | hb'
  · have hc' := h.mp hb'
    rw [← turn_flip u hb hc, ← turn_flip v hc ha, ← turn_flip w ha hb]
    exact tri_pair (neg_ne_zero.mpr ha) (neg_pos.mpr hb') (neg_pos.mpr hc') hu hv hw hs
      (by linarith only [he])
  · exact tri_pair ha hb' (lt_of_le_of_ne (le_of_not_gt (mt h.mpr hb'.not_gt)) hc.symm)
      hu hv hw hs he

lemma turns {a b c u v w : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hs : u+v+w=1) (he : a*u+b*v+c*w=0) :
    turn b c u + turn c a v + turn a b w = hit u v w := by
  by_cases h : b < 0 ↔ c < 0
  · exact tri_pair_any ha hb hc hu hv hw hs he h
  by_cases j : c < 0 ↔ a < 0
  · have h' := tri_pair_any hb hc ha hv hw hu (by linarith only [hs])
      (by linarith only [he]) j
    rw [show hit v w u = hit u v w by simp only [hit,and_comm,and_left_comm]] at h'
    linarith only [h']
  · have k : a < 0 ↔ b < 0 := by tauto
    have h' := tri_pair_any hc ha hb hw hu hv (by linarith only [hs])
      (by linarith only [he]) k
    rw [show hit w u v = hit u v w by simp only [hit,and_assoc,and_comm]] at h'
    linarith only [h']

def edge (x a b : E) : ℝ := turn (a 0 - x 0) (b 0 - x 0) (det a b x)

def loop (x a b c : E) : ℝ := edge x b c + edge x c a + edge x a b

lemma loop_cell {a b c : E} (hd : det a b c ≠ 0) :
    ∀ᵐ x ∂(volume : Measure E), sign (det a b c) * loop x a b c =
      (cell a b c).indicator (fun _ => (2 : ℝ)) x := by
  have hbc : det b c a ≠ 0 := by rwa [det_next]
  have hca : det c a b ≠ 0 := by rwa [det_next] 
  filter_upwards [ae_coord_ne a, ae_coord_ne b, ae_coord_ne c,
    ae_det_ne hbc, ae_det_ne hca, ae_det_ne hd] with x hx hy hz hu hv hw
  unfold loop edge
  rw [mul_add,mul_add,turn_div _ _ _ hd,turn_div _ _ _ hd,turn_div _ _ _ hd]
  rw [turns hx hy hz (div_ne_zero hu hd) (div_ne_zero hv hd) (div_ne_zero hw hd)
    (by rw [← add_div, ← add_div, det_split, div_self hd])
    (by field_simp; linarith only [det_center a b c x])]
  simp only [Set.indicator,mem_cell hd,hit]

end PentMix.Table
