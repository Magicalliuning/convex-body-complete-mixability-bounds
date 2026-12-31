import PlaneFrame

/- Each change of section variables is conjugate to
   ((U,V),t) ↦ ((t,t-2-V),2+U).
   Its linear part is a product of two involutions. -/
noncomputable section
open MeasureTheory Set
namespace GaugePlane

def firstFlip : State →ₗ[ℝ] State where
  toFun w := ((w.2,w.1.2),w.1.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def secondFlip : State →ₗ[ℝ] State where
  toFun w := ((w.1.1,w.1.1-w.1.2),w.2)
  map_add' u v := by ext <;> simp; ring
  map_smul' r u := by ext <;> simp; ring

theorem inv_abs_det (L : State →ₗ[ℝ] State) (h : ∀ w, L (L w) = w) :
    |LinearMap.det L| = 1 := by
  have he : L.comp L = LinearMap.id := LinearMap.ext h
  have hs : LinearMap.det L * LinearMap.det L = 1 := by
    rw [← LinearMap.det_comp,he,LinearMap.det_id]
  have hab := abs_nonneg (LinearMap.det L)
  nlinarith only [hab,sq_abs (LinearMap.det L),hs]

def liftFrame (e : V ≃ₗ[ℝ] V) : State ≃ₗ[ℝ] State :=
  e.prodCongr (LinearEquiv.refl ℝ ℝ)

def rotateLinear (e : V ≃ₗ[ℝ] V) : State →ₗ[ℝ] State :=
  (liftFrame e).symm.toLinearMap.comp
    ((secondFlip.comp firstFlip).comp (liftFrame e).toLinearMap)

theorem rotate_det (e : V ≃ₗ[ℝ] V) : |LinearMap.det (rotateLinear e)| = 1 := by
  have h₁ := inv_abs_det firstFlip (fun _ => rfl)
  have h₂ := inv_abs_det secondFlip (by
    intro w
    change ((w.1.1,w.1.1-(w.1.1-w.1.2)),w.2) = w
    simp)
  have he := LinearMap.det_conj (secondFlip.comp firstFlip) (liftFrame e).symm
  change LinearMap.det (rotateLinear e) = _ at he
  rw [he,LinearMap.det_comp,abs_mul,h₂,h₁,one_mul]

def rotate (e : V ≃ₗ[ℝ] V) (w : State) : State :=
  rotateLinear e w + (liftFrame e).symm ((0,-2),2)

theorem rotate_rule (e : V ≃ₗ[ℝ] V) (x : V) (t : ℝ) :
    rotate e (x,t) = (e.symm (t,t-2-(e x).2),2+(e x).1) := by
  change (e.symm (t,t-(e x).2) + e.symm (0,-2),(e x).1+2) = _
  rw [← map_add]
  have he : ((t,t-(e x).2) : V) + (0,-2) = (t,t-2-(e x).2) := by
    ext <;> simp; ring
  rw [he,add_comm ((e x).1)]

theorem rotate_cont (e : V ≃ₗ[ℝ] V) : Continuous (rotate e) :=
  (rotateLinear e).continuous_of_finiteDimensional.add continuous_const

theorem rotate_inj (e : V ≃ₗ[ℝ] V) : Function.Injective (rotate e) := by
  have hn : LinearMap.det (rotateLinear e) ≠ 0 := abs_pos.mp (by rw [rotate_det]; norm_num)
  intro x y he
  exact ((rotateLinear e).equivOfDetNeZero hn).injective (add_right_cancel he)

theorem rotate_vol (e : V ≃ₗ[ℝ] V) :
    MeasurePreserving (rotate e) (volume : Measure State) volume := by
  have := state_haar
  have hn : LinearMap.det (rotateLinear e) ≠ 0 := abs_pos.mp (by rw [rotate_det]; norm_num)
  have hm := (rotate_cont e).measurable
  refine ⟨hm,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  change volume ((rotateLinear e) ⁻¹' ((fun w => w + (liftFrame e).symm ((0,-2),2)) ⁻¹' s)) = _
  rw [Measure.addHaar_preimage_linearMap volume hn,abs_inv,rotate_det,inv_one,
    ENNReal.ofReal_one,one_mul,measure_preimage_add_right]

def basisFor (a b c : Form) : V ≃ₗ[ℝ] V :=
  if h : 0 < factor (frameMap a b c) then
    LinearEquiv.ofBijective (frameMap a b c)
      ⟨frame_inj h,LinearMap.injective_iff_surjective.mp (frame_inj h)⟩
  else LinearEquiv.refl ℝ V

theorem basisFor_eq {a b c : Form} (h : 0 < factor (frameMap a b c)) (w : V) :
    basisFor a b c w = frameMap a b c w := by
  rw [basisFor,dif_pos h]
  rfl

theorem factor_cycle (a b c : Form) :
    factor (frameMap b c a) = factor (frameMap a b c) := by
  simp [factor,cross,frameMap]
  ring

end GaugePlane
