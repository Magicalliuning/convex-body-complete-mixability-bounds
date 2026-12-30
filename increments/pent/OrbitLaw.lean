import OrbitMinimum
import EdgeMixture

/-! The aggregate may contain the linear side weights of a single linear
motion. This is a criterion on one fixed pentagon. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Vary

variable {p : Corners} {n : ℕ} {F : C(E,ℝ)} {d : ℝ}

def MotionLaw (n : ℕ) (p : Corners) : Prop :=
  ∃ (a : ℝ) (M : End2), 0 ≤ a ∧
    Aggregate n p (fun H => a * score H p + speed H p (atList p M))

lemma MotionLaw.of_mix (ho : ordered p) (hz : center p = 0) (hm : Mix (polygon p) n) :
    MotionLaw n p := by
  refine ⟨(n:ℝ)*(volume.real (polygon p))⁻¹,0,
    mul_nonneg (Nat.cast_nonneg n) (inv_nonneg.mpr measureReal_nonneg),?_⟩
  have h (H : C(E,ℝ)) : speed H p (atList p 0) = 0 := by
    simp [speed_eq,rate,det]
  simp only [h,add_zero]
  exact aggregate_uniform ho hz hm

lemma OrbitPrice.excludes (h : OrbitPrice n p F d) (hn : 0 < n) : ¬ MotionLaw n p := by
  rintro ⟨a,M,ha,hμ⟩
  have hv : 0 < a * score F p + speed F p (atList p M) := hμ.positive hn h.margin h.positive
  rw [h.fixed M,add_zero] at hv
  exact hv.not_ge (mul_nonpos_of_nonneg_of_nonpos ha h.negative.le)

theorem motion_iff [NeZero n] (ho : ordered p) (hz : center p = 0) :
    Published (polygon p) n ↔ MotionLaw n p := by
  constructor
  · intro hm
    exact MotionLaw.of_mix ho hz ((published_iff (valid_body ho).1 n).mp hm)
  intro h
  by_contra hf
  obtain ⟨F,d,hp⟩ := orbit_failure ho hz hf
  exact hp.excludes (NeZero.pos n) h

theorem motion_joint [NeZero n] (ho : ordered p) (hz : center p = 0) (h : MotionLaw n p) :
    ∃ μ : Measure (Fin n → E), IsProbabilityMeasure μ ∧
      (∀ i, μ.map (fun x => x i) = (volume (polygon p))⁻¹ • volume.restrict (polygon p)) ∧
      ∀ᵐ x ∂μ, ∑ i, x i = n • (∫ y, y ∂((volume (polygon p))⁻¹ • volume.restrict (polygon p))) :=
  (published_iff (valid_body ho).1 n).mp ((motion_iff ho hz).mpr h)

def sideCoeff (M : End2) (a b x : E) := det 0 (M x) (b-a)

lemma linear_density (M : End2) (p : Corners) (F : C(E,ℝ)) :
    speed F p (atList p M) =
      edgeSum F p
        (fun i => sideCoeff M (p i) (p (Rim.turn i)) (p i))
        (fun i => sideCoeff M (p i) (p (Rim.turn i)) (p (Rim.turn i))) := by
  rw [speed_eq,edgeSum,Fin.sum_univ_five]
  rfl

lemma radial_rate (F : C(E,ℝ)) (a b : E) :
    rate F a b a b = det 0 a b * (tri F a a b + tri F a b b) := by
  simp only [rate,det,PiLp.sub_apply,PiLp.zero_apply]
  ring

def coneSum (p : Corners) (F : C(E,ℝ)) := ∑ i,
  det 0 (p i) (p (Rim.turn i)) *
    (tri F (p i) (p i) (p (Rim.turn i)) + tri F (p i) (p (Rim.turn i)) (p (Rim.turn i)))

theorem cone_eq_speed (p : Corners) (F : C(E,ℝ)) :
    coneSum p F = speed F p (atList p LinearMap.id) := by
  rw [speed_eq,coneSum,Fin.sum_univ_five]
  simp only [atList_eval,LinearMap.id_apply,radial_rate]
  rfl

lemma speed_scale (p : Corners) (F : C(E,ℝ)) (b : ℝ) :
    speed F p (atList p (b • LinearMap.id)) = b * coneSum p F := by
  rw [cone_eq_speed,speed_eq,speed_eq]
  simp only [rate,atList_eval,LinearMap.smul_apply,LinearMap.id_apply,
    det,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul]
  ring

/-- One can mix a fixed fraction of area with the rest on the five
sides in proportion to their cone areas, or use only those sides. -/
theorem cone_iff [NeZero n] (ho : ordered p) (hz : center p = 0) :
    Published (polygon p) n ↔
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ Aggregate n p (fun H => a * score H p + b * coneSum p H) := by
  constructor
  · intro hm
    refine ⟨(n:ℝ)*(volume.real (polygon p))⁻¹,0,
      mul_nonneg (Nat.cast_nonneg n) (inv_nonneg.mpr measureReal_nonneg),le_rfl,?_⟩
    simp only [zero_mul,add_zero]
    exact aggregate_uniform ho hz ((published_iff (valid_body ho).1 n).mp hm)
  rintro ⟨a,b,ha,_,h⟩
  apply (motion_iff ho hz).mpr
  refine ⟨a,b • LinearMap.id,ha,?_⟩
  simp only [speed_scale]
  exact h

end PentMix.Table.Vary
