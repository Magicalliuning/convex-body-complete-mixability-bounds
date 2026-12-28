import RimCompare

/- In coordinates of the two supporting forms, the branch with positive
   orientation sends ((u,v),r) to ((r,-r-v),r+u), and the negative one
   uses -u in the last coordinate. Both have unit absolute determinant.
   The conjugation argument is adapted from the plane gauge charts. -/
noncomputable section
open Set MeasureTheory
namespace GaugePlane.Rim

def flip₁ : State →ₗ[ℝ] State where
  toFun w := ((w.2,w.1.2),w.1.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flip₂ : State →ₗ[ℝ] State where
  toFun w := ((w.1.1,-w.1.1-w.1.2),-w.2)
  map_add' u v := by ext <;> simp <;> ring
  map_smul' r u := by ext <;> simp; ring

def flip₃ : State →ₗ[ℝ] State where
  toFun w := (w.1,w.1.1-w.2)
  map_add' u v := by ext <;> simp; ring
  map_smul' r u := by ext <;> simp; ring

theorem inv_det (L : State →ₗ[ℝ] State) (h : ∀ w, L (L w) = w) :
    |LinearMap.det L| = 1 := by
  have he : L.comp L = LinearMap.id := LinearMap.ext h
  have hs : LinearMap.det L * LinearMap.det L = 1 := by
    rw [← LinearMap.det_comp,he,LinearMap.det_id]
  have hab := abs_nonneg (LinearMap.det L)
  nlinarith only [hab,sq_abs (LinearMap.det L),hs]

def change (side : Bool) : State →ₗ[ℝ] State :=
  if side then flip₃.comp (flip₂.comp flip₁) else flip₂.comp flip₁

theorem change_det (side : Bool) : |LinearMap.det (change side)| = 1 := by
  have h₁ := inv_det flip₁ (fun _ => rfl)
  have h₂ := inv_det flip₂ (by
    intro w
    change ((w.1.1,-w.1.1-(-w.1.1-w.1.2)),- -w.2) = w
    simp)
  have h₃ := inv_det flip₃ (by
    intro w
    change (w.1,w.1.1-(w.1.1-w.2)) = w
    simp)
  cases side <;> simp [change,LinearMap.det_comp,abs_mul,h₁,h₂,h₃]

def coords (a b : Form) : V ≃ₗ[ℝ] V :=
  if h : factor (a.prod b) ≠ 0 then
    LinearEquiv.ofBijective (a.prod b)
      ⟨frame_inj h,LinearMap.injective_iff_surjective.mp (frame_inj h)⟩
  else LinearEquiv.refl ℝ V

theorem coords_eq {a b : Form} (h : factor (a.prod b) ≠ 0) (x : V) :
    coords a b x = (a x, b x) := by
  rw [coords,dif_pos h]
  rfl

def extend (a b : Form) : State ≃ₗ[ℝ] State :=
  (coords a b).prodCongr (LinearEquiv.refl ℝ ℝ)

def chart (side : Bool) (a b : Form) : State →ₗ[ℝ] State :=
  (extend a b).symm.toLinearMap.comp ((change side).comp (extend a b).toLinearMap)

variable {p : V → ℝ} {P : Polygon p} {a b : P.Face} {x y z : V} {r : ℝ}

theorem Frame.image (h : Frame P a b x r y z) (side : Bool) :
    chart side a.val b.val (x,r) = (y, if side then r+a.val x else -a.val x) := by
  apply (extend a.val b.val).injective
  change extend a.val b.val ((extend a.val b.val).symm
    (change side (coords a.val b.val x,r))) =
      (coords a.val b.val y, if side then r+a.val x else -a.val x)
  rw [LinearEquiv.apply_symm_apply,coords_eq h.det_ne,coords_eq h.det_ne,h.left,h.rev.az]
  cases side
  · rfl
  · change ((r,-r-b.val x),r - -a.val x) = ((r,-r-b.val x),r+a.val x)
    rw [sub_neg_eq_add]

theorem chart_det (s : Bool) (a b : Form) : |LinearMap.det (chart s a b)| = 1 := by
  have he := LinearMap.det_conj (change s) (extend a b).symm
  change LinearMap.det (chart s a b) = _ at he
  rw [he,change_det]

theorem chart_nz (s : Bool) (a b : Form) : LinearMap.det (chart s a b) ≠ 0 :=
  abs_pos.mp (by rw [chart_det]; norm_num)

theorem chart_embed (s : Bool) (a b : Form) : MeasurableEmbedding (chart s a b) :=
  ((chart s a b).equivOfDetNeZero (chart_nz s a b)).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding

theorem chart_pres (s : Bool) (a b : Form) :
    MeasurePreserving (chart s a b) (volume : Measure State) volume := by
  have := state_haar
  have hm := (chart_embed s a b).measurable
  refine ⟨hm,Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply hm hS,Measure.addHaar_preimage_linearMap volume (chart_nz s a b),
    abs_inv,chart_det,inv_one,ENNReal.ofReal_one,one_mul]

end GaugePlane.Rim
