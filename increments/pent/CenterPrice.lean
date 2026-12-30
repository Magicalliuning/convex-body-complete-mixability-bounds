import CenterMotion

/-! Remove the linear cost of moving the centroid. This makes the
unconstrained first variation zero along every admissible motion. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Vary
open Normalize

variable {p v : Corners} {F : C(E,ℝ)} {n : ℕ}

def corrected (F : C(E,ℝ)) (a b : ℝ) :=
  F - a • coord 0 - b • coord 1

lemma corrected_eval (F : C(E,ℝ)) (a b : ℝ) (x : E) :
    corrected F a b x = F x - a*coord 0 x - b*coord 1 x := rfl

lemma corrected_tri (F : C(E,ℝ)) (a b : ℝ) (x y z : E) :
    tri (corrected F a b) x y z =
      tri F x y z - a*tri (coord 0) x y z - b*tri (coord 1) x y z := by
  have hi (H : C(E,ℝ)) : IntegrableOn (fun t => H (pt x y z t)) S volume :=
    (H.continuous.comp (cont_pt x y z)).continuousOn.integrableOn_compact compact_S
  have hj : IntegrableOn (fun t => F (pt x y z t)-a*coord 0 (pt x y z t)) S volume :=
    (hi F).sub ((hi _).const_mul a)
  simp only [tri,corrected_eval]
  rw [integral_sub hj ((hi (coord 1)).const_mul b),integral_sub (hi F) ((hi (coord 0)).const_mul a),
    integral_const_mul,integral_const_mul]

lemma Global.corrected (h : Global n F) (a b : ℝ) : Global n (Vary.corrected F a b) := by
  intro x hx
  have he (i : Fin 2) : ∑ j, coord i (x j) = 0 := by
    change ∑ j, (EuclideanSpace.proj i : E →L[ℝ] ℝ) (x j) = 0
    rw [← map_sum,hx,map_zero]
  simp only [corrected_eval,Finset.sum_sub_distrib,← Finset.mul_sum,he,mul_zero,sub_zero]
  exact h x hx

lemma corrected_score (F : C(E,ℝ)) (p : Corners) (a b : ℝ) :
    score (corrected F a b) p = score F p - a*score (coord 0) p - b*score (coord 1) p := by
  simp only [score,piece,corrected_tri]
  ring

def rate (F : C(E,ℝ)) (x y u v : E) :=
  det 0 u (y-x) * tri F x x y + det 0 v (y-x) * tri F x y y

theorem speed_eq (F : C(E,ℝ)) (p v : Corners) :
    speed F p v = rate F (p 0) (p 1) (v 0) (v 1) + rate F (p 1) (p 2) (v 1) (v 2) +
      rate F (p 2) (p 3) (v 2) (v 3) + rate F (p 3) (p 4) (v 3) (v 4) +
      rate F (p 4) (p 0) (v 4) (v 0) := by
  simp only [speed,flux,changeEdge,zero_smul,add_zero,rate]

lemma rate_sub (F : C(E,ℝ)) (x y v w u : E) :
    rate F x y (v-u) (w-u) = rate F x y v w - rate F x y u u := by
  simp only [rate,det,PiLp.sub_apply,PiLp.zero_apply]
  ring

lemma velocity_rate (F : C(E,ℝ)) (p v : Corners) :
    speed F p (velocity p v 0) = speed F p v - speed F p (fun _ => drift p v 0) := by
  simp only [speed_eq,velocity,rate_sub]
  ring

lemma price_basis (F : C(E,ℝ)) (x y u : E) :
    rate F x y u u = u 0 * rate F x y (xy 1 0) (xy 1 0) +
      u 1 * rate F x y (xy 0 1) (xy 0 1) := by
  simp [rate,det,xy]
  ring

lemma constant_rate (F : C(E,ℝ)) (p : Corners) (u : E) :
    speed F p (fun _ => u) = u 0 * speed F p (fun _ => xy 1 0) +
      u 1 * speed F p (fun _ => xy 0 1) := by
  simp only [speed_eq,price_basis F _ _ u]
  ring

lemma corrected_rate (F : C(E,ℝ)) (p v : Corners) (a b : ℝ) :
    speed (corrected F a b) p v = speed F p v -
      a*speed (coord 0) p v - b*speed (coord 1) p v := by
  simp only [speed_eq,rate,corrected_tri]
  ring

def calibrated (p : Corners) (F : C(E,ℝ)) :=
  corrected F (speed F p (fun _ => xy 1 0)/area p)
    (speed F p (fun _ => xy 0 1)/area p)

theorem Worst.corrected_speed (h : Worst n F p) (hv : free p v) :
    speed (calibrated p F) p v = 0 := by
  have he := h.stationary hv
  rw [velocity_rate,constant_rate] at he
  have hi (i : Fin 2) : drift p v 0 i = (area p)⁻¹ * speed (coord i) p v := by
    unfold drift
    rw [move_zero]
    rfl
  rw [hi,hi] at he
  rw [calibrated,corrected_rate]
  rw [div_eq_mul_inv,div_eq_mul_inv]
  linarith only [he]

theorem Worst.calibration (h : Worst n F p) :
    Global n (calibrated p F) ∧ score (calibrated p F) p < 0 ∧
      ∀ v, free p v → speed (calibrated p F) p v = 0 := by
  refine ⟨h.valid.corrected _ _,?_,fun _ hv => h.corrected_speed hv⟩
  rw [calibrated,corrected_score,centered_moment h.limit 0,centered_moment h.limit 1,
    mul_zero,mul_zero,sub_zero,sub_zero]
  exact h.neg

end PentMix.Table.Vary
