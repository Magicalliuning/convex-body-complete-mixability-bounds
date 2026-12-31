import RimLayer

/- Determinants and the open perturbation lemma are taken from the checked
   planar gauge proof. The lens below has two prescribed rim levels. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace GaugePlane.Rim

def cross (x y : V) : ℝ := x.1*y.2 - x.2*y.1
def turn (x : V) : V := (-x.2,x.1)

theorem cross_cont (x : V) : Continuous (cross x) := by
  unfold cross
  fun_prop

theorem cross_cycle {x y z : V} (he : x+y+z = 0) : cross y z = cross x y := by
  have hz : z = -(x+y) := eq_neg_of_add_eq_zero_right he
  rw [hz]
  simp only [cross, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add]
  ring

theorem cross_move {x : V} (hx : x ≠ 0) (y : V) {r : ℝ} (hr : 0 < r) :
    cross x y < cross x (y + r • turn x) := by
  have h : 0 < x.1^2+x.2^2 := by
    by_cases h₁ : x.1 = 0
    · have h₂ : x.2 ≠ 0 := fun hz => hx (Prod.ext h₁ hz)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₂)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₁) (sq_nonneg _)
  simp only [cross,turn,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith only [mul_pos hr h]

theorem step_inside {s : Set V} {y : V} (hs : IsOpen s) (hy : y ∈ s) (d : V) :
    ∃ r : ℝ, 0 < r ∧ y + r • d ∈ s := by
  have hc : Continuous (fun r : ℝ => y + r • d) := by fun_prop
  have hm : (0:ℝ) ∈ (fun r : ℝ => y + r • d) ⁻¹' s := by simpa
  have he := (hs.preimage hc).eventually_mem hm
  have hgt : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  exact (hgt.and (he.filter_mono nhdsWithin_le_nhds)).exists

def factor (L : V →ₗ[ℝ] V) : ℝ :=
  cross (L (1,0)) (L (0,1))

theorem cross_linear (L : V →ₗ[ℝ] V) (x y : V) :
    cross (L x) (L y) = factor L * cross x y := by
  have hs (w : V) : L w = w.1 • L (1,0) + w.2 • L (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  rw [hs x,hs y]
  simp only [factor,cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem frame_inj {L : V →ₗ[ℝ] V} (h : factor L ≠ 0) : Function.Injective L := by
  intro x y he
  have e (w : V) : cross x w = cross y w := by
    apply mul_left_cancel₀ h
    rw [← cross_linear,← cross_linear,he]
  exact Prod.ext (by simpa [cross] using e (0,1)) (by simpa [cross] using e (1,0))

variable {p : V → ℝ} {x y z : V} {r : ℝ}

def lens (p : V → ℝ) (x : V) (r : ℝ) : Set V :=
  {y | p y ≤ r ∧ p (-(x+y)) ≤ r}

theorem lens_raise (hp : Shape p) (hx : x ≠ 0) (hy : p y < r)
    (hz : p (-(x+y)) < r) : ∃ w ∈ lens p x r, cross x y < cross x w := by
  have hd : Continuous (fun y => p (-(x+y))) :=
    hp.cont.comp (continuous_const.add continuous_id').neg
  obtain ⟨t,ht,h⟩ := step_inside ((isOpen_lt hp.cont (continuous_const (y := r))).inter
    (isOpen_lt hd (continuous_const (y := r)))) (y := y) ⟨hy,hz⟩ (turn x)
  exact ⟨_,⟨le_of_lt h.1,le_of_lt h.2⟩,cross_move hx y ht⟩

theorem lens_push (hp : Shape p) (hs : ∀ u, p (-u) = p u)
    (he : x+y+z = 0) (hy : p y < r) (hz : p z ≤ r) :
    ∃ y' z', x+y'+z'=0 ∧ p y' < r ∧ p z' < r ∧ cross x y' = cross x y := by
  have hc : Continuous (fun t : ℝ => p (y - t • x)) := hp.cont.comp (by fun_prop : Continuous (fun t : ℝ => y - t • x))
  have ho : ∀ᶠ t in 𝓝 (0:ℝ), p (y - t • x) < r :=
    (hc.tendsto 0).eventually_lt_const (by simpa using hy)
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hu,hv,ht'⟩ := (ht.and ((ho.and
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨y - t • x,z + t • x,by linear_combination (norm := module) he, hv,?_,?_⟩
  · have he' : z + t • x = (1-t) • z + t • (-y) := by
      rw [show x = -(y+z) by rw [add_assoc] at he; exact eq_neg_of_add_eq_zero_left he]
      module
    rw [he']
    have ht0 : 0 ≤ 1-t := sub_nonneg.mpr ht'.le
    refine (hp.add _ _).trans_lt ?_
    rw [hp.hom ht0,hp.hom hu.le,hs]
    linarith only [mul_le_mul_of_nonneg_left hz ht0,mul_lt_mul_of_pos_left hy hu]
  · simp [cross]
    ring

theorem cross_swap (he : x+y+z=0) : cross x z = -cross x y := by
  rw [show z = -(x+y) from eq_neg_of_add_eq_zero_right he]
  simp [cross]
  ring

theorem rim_exists (hp : Shape p) (hs : ∀ u, p (-u) = p u) (hx : x ≠ 0)
    (hi : p x < r) :
    ∃ y z, x+y+z=0 ∧ 0 < cross x y ∧ p y = r ∧ p z = r := by
  have hc : IsCompact (lens p x r) :=
    (hp.sublevel r).inter_right (isClosed_le
      (hp.cont.comp (continuous_const.add continuous_id').neg) continuous_const)
  have h0 : (0:V) ∈ lens p x r := ⟨hp.at_zero.le.trans ((hp.nn x).trans hi.le),
    by simpa [hs] using hi.le⟩
  obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn ⟨0,h0⟩ (cross_cont x).continuousOn
  have hpos : 0 < cross x y := by
    obtain ⟨w,hw,hh⟩ := lens_raise hp hx (hp.at_zero.trans_lt ((hp.nn x).trans_lt hi))
      (by simp only [add_zero,hs,hi])
    simpa only [cross,Prod.fst_zero,Prod.snd_zero,mul_zero,sub_self] using hh.trans_le (hmax hw)
  let z := -(x+y)
  have he : x+y+z = 0 := add_neg_cancel _
  have bad (v w : V) (h : x+v+w=0) (hv : p v < r) (hw : p w < r)
      (hxy : cross x v = cross x y) : False := by
    rw [show w = -(x+v) from eq_neg_of_add_eq_zero_right h] at hw
    obtain ⟨u,hu,h'⟩ := lens_raise hp hx hv hw
    rw [hxy] at h'
    exact h'.not_ge (hmax hu)
  refine ⟨y,z,he,hpos,le_antisymm hy.1 ?_,le_antisymm hy.2 ?_⟩
  · by_contra! h
    obtain ⟨v,w,hsum,hv,hw,heq⟩ := lens_push hp hs he h hy.2
    exact bad v w hsum hv hw heq
  · by_contra! h
    have he' : x + z + y = 0 := by rw [add_right_comm]; exact he
    obtain ⟨v,w,hsum,hv,hw,heq⟩ := lens_push hp hs he' h hy.1
    exact bad w v (by rw [add_right_comm]; exact hsum) hw hv
      (by rw [cross_swap hsum,heq,cross_swap he,neg_neg])

def generic (P : Polygon p) (x : V) : Prop :=
  x ≠ 0 ∧ ∀ a : P.Face, a.val ≠ 0 → a.val x ≠ 0

theorem generic_ae (P : Polygon p) : ∀ᵐ x ∂(volume : Measure V), generic P x := by
  have := area_haar
  have hn : ∀ᵐ x ∂(volume : Measure V), x ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq,not_not]
    exact measure_singleton _
  refine hn.and (ae_all_iff.mpr fun a => ?_)
  by_cases ha : a.val = 0
  · exact Eventually.of_forall fun _ h => (h ha).elim
  have hn : LinearMap.ker a.val ≠ ⊤ := by rwa [Ne, LinearMap.ker_eq_top]
  have h : ∀ᵐ x ∂(volume : Measure V), x ∉ LinearMap.ker a.val := by
    rw [ae_iff]
    simp only [not_not]
    exact Measure.addHaar_submodule volume _ hn
  exact h.mono fun _ hx _ => fun he => hx (LinearMap.mem_ker.mpr he)

variable {P : Polygon p} {a b : P.Face}

structure Frame (P : Polygon p) (a b : P.Face) (x : V) (r : ℝ) (y z : V) : Prop where
  sum : x+y+z=0
  left : a.val y = r
  right : b.val z = r
  ax : a.val x ∈ Ioo (-r) 0
  bx : b.val x ∈ Ioo (-r) 0

theorem face_coord (hs : ∀ u, p (-u) = p u) (hg : generic P x)
    (he : x+y+z=0) (hi : p x < r) (hy : a.val y = r) (hz : p z = r) :
    a.val x ∈ Ioo (-r) 0 := by
  have hv := P.below a (-x)
  rw [map_neg,hs] at hv
  have hw := P.below a (-z)
  rw [map_neg,hs,hz] at hw
  have hax : a.val x ≠ 0 := hg.2 a (by
    intro h
    rw [h,LinearMap.zero_apply] at hy
    linarith only [hi,hy,P.geom.nn x])
  have h := congrArg a.val he
  rw [map_add,map_add,map_zero,hy] at h
  exact ⟨by linarith,lt_of_le_of_ne (by linarith) hax⟩

theorem Frame.rev (h : Frame P a b x r y z) : Frame P b a x r z y :=
  ⟨by rw [add_right_comm]; exact h.sum,h.right,h.left,h.bx,h.ax⟩

theorem Frame.az (h : Frame P a b x r y z) : a.val z = -r-a.val x := by
  have he := congrArg a.val h.sum
  rw [map_add,map_add,map_zero,h.left] at he
  linarith

theorem Frame.rpos (h : Frame P a b x r y z) : 0 < r := by
  linarith only [h.ax.1,h.ax.2]

theorem Frame.det (h : Frame P a b x r y z) :
    0 < factor (a.val.prod b.val) * cross x y := by
  rw [← cross_cycle h.sum,← cross_linear]
  change 0 < a.val y * b.val z - b.val y * a.val z
  rw [h.left,h.right,h.az,h.rev.az]
  linarith only [mul_pos h.rpos (neg_pos.mpr h.ax.2),
    mul_pos (neg_pos.mpr h.bx.2) (show 0 < r+a.val x by linarith only [h.ax.1])]

theorem Frame.det_ne (h : Frame P a b x r y z) : factor (a.val.prod b.val) ≠ 0 :=
  left_ne_zero_of_mul h.det.ne'

end GaugePlane.Rim
