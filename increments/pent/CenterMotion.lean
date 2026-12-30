import CenterList

/-! Recenter each nearby competitor. The resulting velocity uses the changes
of the two coordinate integrals and the actual area. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace PentMix.Table.Vary

variable {p v : Corners} {F : C(E,ℝ)} {n : ℕ}

def free (p v : Corners) : Prop := ∀ᶠ t : ℝ in 𝓝 0, move p v t ∈ admissible

def speed (F : C(E,ℝ)) (p v : Corners) := flux F p v 0

def driftVec (p v : Corners) (t : ℝ) : E :=
  WithLp.toLp 2 (fun i => flux (coord i) p v t)

def drift (p v : Corners) (t : ℝ) := (area (move p v t))⁻¹ • driftVec p v t

def velocity (p v : Corners) (t : ℝ) : Corners := fun i => v i-drift p v t

lemma move_zero (p v : Corners) : move p v 0 = p := by funext i;simp [move]

lemma move_cont (p v : Corners) : Continuous (move p v) := by
  exact continuous_pi fun i => continuous_const.add (continuous_id.smul continuous_const)

lemma driftVec_cont (p v : Corners) : Continuous (driftVec p v) := by
  have he : driftVec p v = fun t =>
      Normalize.xy (flux (coord 0) p v t) (flux (coord 1) p v t) := by
    funext t;ext i;fin_cases i <;> rfl
  rw [he]
  have hi (i : Fin 2) : Continuous (flux (coord i) p v) :=
    (flux_cont (coord i) p).comp (show Continuous (fun t : ℝ => (v,t)) from continuous_const.prodMk continuous_id)
  exact Skip.cont_xy (hi 0) (hi 1)

lemma drift_cont (h : area p ≠ 0) (v : Corners) : ContinuousAt (drift p v) 0 := by
  have hm : area (move p v 0) ≠ 0 := by rwa [move_zero]
  have hi : ContinuousAt (fun t => area (move p v t)) 0 :=
    (area_cont.comp (move_cont p v)).continuousAt
  exact (hi.inv₀ hm).smul (driftVec_cont p v).continuousAt

lemma velocity_cont (h : area p ≠ 0) (v : Corners) : ContinuousAt (velocity p v) 0 := by
  refine continuousAt_pi.mpr fun i => ?_
  exact continuousAt_const.sub (drift_cont h v)

lemma drift_formula (hp : p ∈ closure family) (v : Corners) (t : ℝ) :
    center (move p v t) = t • drift p v t := by
  ext i
  change (area (move p v t))⁻¹ * score (coord i) (move p v t) =
     t * ((area (move p v t))⁻¹ * flux (coord i) p v t)
  rw [score_move,centered_moment hp i]
  ring

lemma centered_move (hp : p ∈ closure family) (v : Corners) (t : ℝ) :
    centered (move p v t) = move p (velocity p v t) t := by
  funext i
  unfold centered shiftBy
  rw [drift_formula hp]
  change p i + t • v i - t • drift p v t = p i + t • (v i - drift p v t)
  rw [smul_sub]
  abel

lemma two_sided_zero {f : ℝ → ℝ} (hc : ContinuousAt f 0)
    (h : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t*f t) : f 0 = 0 := by
  rcases lt_trichotomy (f 0) 0 with hn|he|hp
  · obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
      (h.and (hc.eventually_lt continuousAt_const hn))
    have h₀ : 0 < δ/2 := by positivity
    have hh := hd (show dist (δ/2) 0 < δ by rw [Real.dist_eq,sub_zero,abs_of_pos h₀];linarith)
    exact False.elim ((mul_neg_of_pos_of_neg h₀ hh.2).not_ge hh.1)
  · exact he
  · obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
      (h.and (continuousAt_const.eventually_lt hc hp))
    have h₀ : 0 < δ/2 := by positivity
    have hh := hd (show dist (-(δ/2)) 0 < δ by
      rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos h₀];linarith)
    exact False.elim ((mul_neg_of_neg_of_pos (neg_neg_of_pos h₀) hh.2).not_ge hh.1)

lemma path_cont {X : Type} [TopologicalSpace X] {m : X × ℝ → ℝ} {w : ℝ → X}
    (hm : Continuous m) (hw : ContinuousAt w 0) :
    ContinuousAt (fun t => m (w t,t)) 0 := by
  have hp : ContinuousAt (fun t => (w t,t)) 0 := hw.prodMk continuousAt_id
  exact hm.continuousAt.comp hp

lemma motion_cont (h : 0 < area p) (v : Corners) (F : C(E,ℝ)) :
    ContinuousAt (fun t => flux F p (velocity p v t) t) 0 :=
  path_cont (m:=fun v : Corners × ℝ => flux F p v.1 v.2) (w:=velocity p v)
    (flux_cont F p) (velocity_cont h.ne' v)

lemma motion_positive (h : 0 < area p) (v : Corners) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < area (move p v t) := by
  have hm : 0 < area (move p v 0) := by rw [move_zero];exact h
  have hc : ContinuousAt (fun t => area (move p v t)) 0 :=
    (area_cont.comp (move_cont p v)).continuousAt
  exact continuousAt_const.eventually_lt hc hm

lemma Worst.slope (h : Worst n F p) (v : Corners) (t : ℝ)
    (ht : move p v t ∈ admissible) (ha : 0 < area (move p v t)) :
    0 ≤ t*flux F p (velocity p v t) t := by
  have hle := h.least (centered (move p v t)) (center_limit (p:=move p v t) ht ha.ne')
  have he : score F (centered (move p v t)) =
      score F p + t*flux F p (velocity p v t) t :=
    (congrArg (score F) (centered_move h.limit v t)).trans (score_move F p (velocity p v t) t)
  have peel (a b : ℝ) (h : a ≤ a+b) : 0 ≤ b := by linarith only [h]
  exact peel _ _ (hle.trans_eq he)

theorem Worst.stationary (h : Worst n F p) (hv : free p v) :
    speed F p (velocity p v 0) = 0 := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t*flux F p (velocity p v t) t :=
    (hv.and (motion_positive h.positive v)).mono (fun t ht => h.slope v t ht.1 ht.2)
  exact two_sided_zero (f:=fun t => flux F p (velocity p v t) t)
    (motion_cont h.positive v F) he

end PentMix.Table.Vary
