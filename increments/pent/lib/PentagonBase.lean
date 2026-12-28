import PentagonSpec
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Convex.KreinMilman

/-! The geometry, the prescribed constant and the same-marginal addition
rule. The latter is the usual rule, e.g. Kulhia v2, Remark 81. -/
noncomputable section
open MeasureTheory Set
namespace PentMix
variable {P : Set E} {n m : ℕ}

theorem IsPentagon.hull (h : IsPentagon P) : convexHull ℝ (P.extremePoints ℝ) = P := by
  have hf : (P.extremePoints ℝ).Finite := finite_of_ncard_ne_zero (by rw [h.2.2.2]; decide)
  rw [← (hf.isCompact_convexHull ℝ).isClosed.closure_eq]
  exact closure_convexHull_extremePoints h.1 h.2.1

theorem integrable_unif {F : Type} [NormedAddCommGroup F] {f : E → F}
    (h : IsPentagon P) (hf : Continuous f) : Integrable f (uniformOn P) := by
  have hfi : Integrable f (volume.restrict P) := hf.continuousOn.integrableOn_compact h.1
  exact hfi.smul_measure (ENNReal.inv_ne_top.mpr (area_pos h).ne')

theorem Joint.sum_eq_centroid {s : E} (h : IsPentagon P) (hj : Joint P n s) :
    s = n • centroid P := by
  obtain ⟨μ, hp, hm, hs⟩ := hj
  have hi (i : Fin n) : Integrable (fun x => x i) μ := by
    have h' : Integrable (fun x : E => x) (μ.map (fun x => x i)) := by
      rw [hm]
      exact integrable_unif h continuous_id
    exact (integrable_map_measure continuous_id.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp h'
  have he (i : Fin n) : (∫ x, x i ∂μ) = centroid P := by
    rw [centroid, ← hm i]
    exact (integral_map (μ := μ) (φ := fun x => x i) (f := fun x : E => x)
      (measurable_pi_apply i).aemeasurable
      (show Continuous (fun y : E => y) from continuous_id).aestronglyMeasurable).symm
  calc
    s = ∫ _x, s ∂μ := by simp
    _ = ∫ x, ∑ i, x i ∂μ := integral_congr_ae (Filter.Eventually.mono hs fun _ hx => hx.symm)
    _ = ∑ i, ∫ x, x i ∂μ :=
      integral_finsetSum Finset.univ (f := fun i (x : Fin n → E) => x i) (fun i _ => hi i)
    _ = n • centroid P := by simp [he]

theorem Joint.add {s t : E} (hx : Joint P n s) (hy : Joint P m t) :
    Joint P (n+m) (s+t) := by
  obtain ⟨μ, hp, hm, hs⟩ := hx
  obtain ⟨ν, hq, hn, ht⟩ := hy
  let A := fun z : (Fin n → E) × (Fin m → E) => Fin.append z.1 z.2
  have ha : Measurable A := by
    refine measurable_pi_lambda _ (fun i => ?_)
    induction i using Fin.addCases with
    | left i => simpa only [A, Fin.append_left] using
        (show Measurable (fun z : (Fin n → E) × (Fin m → E) => z.1 i) from
          (measurable_pi_apply i).comp measurable_fst)
    | right i => simpa only [A, Fin.append_right] using
        (show Measurable (fun z : (Fin n → E) × (Fin m → E) => z.2 i) from
          (measurable_pi_apply i).comp measurable_snd)
  refine ⟨(μ.prod ν).map A, ⟨by rw [Measure.map_apply ha MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩, ?_, ?_⟩
  · intro i
    rw [Measure.map_map (measurable_pi_apply i) ha]
    induction i using Fin.addCases with
    | left i =>
      simp only [Function.comp_def, A, Fin.append_left]
      change (μ.prod ν).map ((fun x => x i) ∘ Prod.fst) = uniformOn P
      rw [← Measure.map_map (measurable_pi_apply i) measurable_fst,
        measurePreserving_fst.map_eq, hm]
    | right i =>
      simp only [Function.comp_def, A, Fin.append_right]
      change (μ.prod ν).map ((fun x => x i) ∘ Prod.snd) = uniformOn P
      rw [← Measure.map_map (measurable_pi_apply i) measurable_snd,
        measurePreserving_snd.map_eq, hn]
  · have H : Continuous (fun x : Fin (n+m) → E => ∑ i, x i) :=
      continuous_finsetSum _ fun i _ => continuous_apply i
    rw [ae_map_iff ha.aemeasurable (isClosed_eq H continuous_const).measurableSet]
    filter_upwards [(measurePreserving_fst (ν := ν)).quasiMeasurePreserving.ae hs,
      (measurePreserving_snd (μ := μ)).quasiMeasurePreserving.ae ht] with z hz hw
    simp only [A, Fin.sum_univ_add, Fin.append_left, Fin.append_right, hz, hw]

theorem Mix.add (hx : Mix P n) (hy : Mix P m) : Mix P (n+m) := by
  rw [Mix, add_smul]
  exact Joint.add hx hy

theorem mix_all_iff (P : Set E) :
    (∀ n : ℕ, 3 ≤ n → Mix P n) ↔ Mix P 3 ∧ Mix P 4 ∧ Mix P 5 := by
  constructor
  · exact fun h => ⟨h 3 le_rfl, h 4 (by decide), h 5 (by decide)⟩
  · rintro ⟨h₃,h₄,h₅⟩ n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h : 6 ≤ n
      · have hx := (ih (n-3) (by omega) (by omega)).add h₃
        rwa [Nat.sub_add_cancel hn] at hx
      · rcases (show n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl
        · exact h₃
        · exact h₄
        · exact h₅

theorem claim_iff : Claim ↔ ∀ P, IsPentagon P → Mix P 3 ∧ Mix P 4 ∧ Mix P 5 :=
  forall_congr' fun P => forall_congr' fun _ => mix_all_iff P

end PentMix
