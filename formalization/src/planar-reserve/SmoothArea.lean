import CorePlane

/- Translates of homothetic area. The bound is valid for arbitrary convex
   cores and requires only the indicated inclusion. -/
noncomputable section
open Set MeasureTheory FinanceSym3 OddCritical Pointwise Filter
namespace PlanarReserve

variable {C S : Set E} {a r : ℝ} {y : E} {n : ℕ} {f : Obs}

def avg (C : Set E) (r : ℝ) (f : Obs) (y : E) :=
  ∫ u, f (y + r • u) ∂uniformOn C

def atRow (r : ℝ) (f : Obs) (y : E) : Obs :=
  f.compContinuous (⟨fun u => y + r • u,by fun_prop⟩ : C(E,E))

theorem avg_cont (hC : IsConvexBody C) (r : ℝ) (f : Obs) :
    Continuous (avg C r f) := by
  let _ := uniform_prob hC
  apply continuous_of_dominated (bound := fun _ => ‖f‖)
  · exact fun y => (atRow r f y).continuous.aestronglyMeasurable
  · exact fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _
  · exact integrable_const _
  · exact Eventually.of_forall fun _ => by fun_prop

def avgTest (hC : IsConvexBody C) (r : ℝ) (f : Obs) : Obs :=
  BoundedContinuousFunction.ofNormedAddCommGroup (avg C r f) (avg_cont hC r f) ‖f‖ (by
    intro y
    let _ := uniform_prob hC
    have h := norm_integral_le_of_norm_le_const (μ := uniformOn C)
      (f := fun u => f (y+r • u)) (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
    rwa [probReal_univ,mul_one] at h)

theorem avg_int (hC : IsConvexBody C) (r : ℝ) (f : Obs) (y : E) :
    Integrable (fun u => f (y+r • u)) (uniformOn C) := by
  let _ := uniform_prob hC
  exact (atRow r f y).integrable _

theorem shift_volume (hr : 0 < r) (y : E) :
    (volume : Measure E).map (fun u => y + r • u) =
      ENNReal.ofReal (density r) • volume := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,Measure.smul_apply,smul_eq_mul]
  change volume ((fun u : E => r • u) ⁻¹' ((fun v => y+v) ⁻¹' s)) = _
  rw [Measure.addHaar_preimage_smul volume hr.ne',
    (measurePreserving_add_left (volume : Measure E) y).measure_preimage hs.nullMeasurableSet]
  simp only [E,finrank_euclideanSpace_fin,abs_of_pos (by positivity : 0 < (r^2)⁻¹),density]

theorem shift_dom (hC : IsConvexBody C) (hr : 0 < r)
    (hy : ∀ u ∈ C, y + r • u ∈ C) :
    (uniformOn C).map (fun u => y + r • u) ≤ ENNReal.ofReal (density r) • uniformOn C := by
  have hm : Measurable (fun u : E => y+r • u) := by fun_prop
  have sub : C ⊆ (fun u => y + r • u) ⁻¹' C := fun _ hu => hy _ hu
  have hd := Measure.map_mono (Measure.restrict_mono_set volume sub) hm
  rw [← Measure.restrict_map hm hC.1.measurableSet,shift_volume hr,Measure.restrict_smul] at hd
  rw [uniformOn,Measure.map_smul,smul_comm (ENNReal.ofReal (density r)) (volume C)⁻¹]
  apply Measure.le_iff.mpr
  intro A _
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_right (Measure.le_iff'.mp hd A) _

theorem avg_dom (hC : IsConvexBody C) (hr : 0 < r)
    (hy : ∀ u ∈ C, y + r • u ∈ C) (g : E → ℝ) (hg : Continuous g) (h : ∀ u ∈ C, 0 ≤ g u) :
    (∫ u, g (y+r • u) ∂uniformOn C) ≤ density r * ∫ u, g u ∂uniformOn C := by
  let _ := uniform_prob hC
  have hi := compact_integrable hC.1 (uniform_mem hC) hg
  have hn : 0 ≤ᵐ[ENNReal.ofReal (density r) • uniformOn C] g :=
    Measure.smul_absolutelyContinuous.ae_le ((uniform_mem hC).mono fun u hu => h u hu)
  have he := integral_mono_measure (shift_dom hC hr hy) hn
    (hi.smul_measure ENNReal.ofReal_ne_top)
  have hm : Measurable (fun u : E => y+r • u) := by fun_prop
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable,integral_smul_measure,
    ENNReal.toReal_ofReal (by unfold density; positivity),smul_eq_mul] at he
  exact he

theorem avg_balanced (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hsub : C ⊆ S) (hn : 2 ≤ n) (hf : BalancedTest n S f)
    {Z : Set E} {l : E → E} (hl : ∀ z ∈ Z, ∀ u ∈ C, l z + r • u ∈ C)
    (hz : ∀ z : Fin n → E, ∑ i, z i = 0 → ∑ i, l (z i) = 0) :
    BalancedTest n Z (fun z => avg C r f (l z)) := by
  intro z hm he
  apply uniform_rows hC hs hn (fun i => atRow r f (l (z i))) 0
  intro u hu h0
  apply hf (fun i => l (z i)+r • u i) (fun i => hsub (hl _ (hm i) _ (hu i)))
  rw [Finset.sum_add_distrib,← Finset.smul_sum,hz z he,h0,smul_zero,zero_add]

theorem first_row (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hsub : C ⊆ S) {k : ℕ} (hk : 2 ≤ k) (hf : BalancedTest (k+1) S f)
    (x : E) (hx : x ∈ S) (hy : ∀ u ∈ C, y+r • u ∈ C)
    (he : x + (k:ℝ) • y = 0) : 0 ≤ f x + k * avg C r f y := by
  apply neg_le_iff_add_nonneg'.mp
  apply uniform_repeat hC hs hk (atRow r f y) (-f x)
  intro u hu hu0
  let v : Fin (k+1) → E := Fin.cons x (fun i => y+r • u i)
  have hv (i : Fin (k+1)) : v i ∈ S := by
    refine Fin.cases hx (fun j => ?_) i
    simpa only [v,Fin.cons_succ] using hsub (hy _ (hu j))
  have hv0 : ∑ i, v i = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [v,Fin.cons_zero,Fin.cons_succ,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,← Finset.smul_sum,hu0,smul_zero,add_zero]
    rwa [← Nat.cast_smul_eq_nsmul ℝ]
  have h := hf v hv hv0
  rw [Fin.sum_univ_succ] at h
  simp only [v,Fin.cons_zero,Fin.cons_succ] at h
  exact neg_le_iff_add_nonneg'.mpr h

end PlanarReserve
