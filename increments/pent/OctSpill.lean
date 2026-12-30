import OctBalance

/-! Integrate a paired estimate on the first short strip and a linear cap beyond it. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Eight
open Chord

variable {f : ℝ → ℝ} {u v m C : ℝ}

lemma reflect_integrable (hi : Integrable f volume) (d : ℝ) :
    Integrable (fun x => f (d-x)) volume := by
  have hp : MeasurePreserving (fun x => d-x) volume volume :=
    (measurePreserving_add_left volume d).comp (Measure.measurePreserving_neg volume)
  have hh : Integrable f (volume.map (fun x => d-x)) := by rw [hp.map_eq]; exact hi
  exact (integrable_map_measure hh.aestronglyMeasurable hp.measurable.aemeasurable).mp hh

lemma reflect_interval (f : ℝ → ℝ) (d : ℝ) (h : u ≤ v) :
    (∫ x in Icc u v, f (d-x)) = ∫ x in Icc (d-v) (d-u), f x := by
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h,
    ← intervalIntegral.integral_of_le (sub_le_sub_left h d),
    intervalIntegral.integral_comp_sub_left]

lemma join_int (hi : Integrable f volume) (h₁ : u ≤ m) (h₂ : m ≤ v) :
    (∫ x in Icc u m, f x) + (∫ x in Icc m v, f x) = ∫ x in Icc u v, f x := by
  have ha := side_split hi.integrableOn h₁
  have hb := side_split hi.integrableOn h₂
  have hc := side_split hi.integrableOn (h₁.trans h₂)
  linarith only [ha,hb,hc]

lemma paired_area (hi : Integrable f volume) (hu : u ≤ m)
    (hc : ∀ x ∈ Icc u m, f x + f (2*m-x) ≤ C) :
    (∫ x in Icc u (2*m-u), f x) ≤ (m-u)*C := by
  have hr := reflect_integrable hi (2*m)
  have he : (∫ x in Icc u m, f x+f (2*m-x)) ≤ ∫ _x in Icc u m, C :=
    setIntegral_mono_on (hi.integrableOn.add hr.integrableOn)
      (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc hc
  rw [integral_add hi.integrableOn hr.integrableOn,reflect_interval f (2*m) hu,
    show 2*m-m=m by ring,join_int hi hu (by linarith : m ≤ 2*m-u),
    setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hu),smul_eq_mul] at he
  exact he

variable {P : Set E} {a b : E} {p q L R : ℝ}

theorem Band.spill (h : Band P a b p q L R) :
    (∫ t in Ici (spanY p q), back P a b t) ≤ 523/1000*large L R + 1/3000 := by
  let B := spanY p q
  let U := large L R
  let T := 2*(B+1/15)-B
  have hU : 0 < U := lt_of_lt_of_le (by linarith only [h.loL] : 0 < L) (large_left L R)
  have hB : 0 ≤ B := by unfold B; linarith only [h.bounds.2.2.1]
  have hT : B+1/15 ≤ T := by unfold T;linarith
  have h₁ : (∫ t in Icc B T, back P a b t) ≤
      (B+1/15-B)*(2*(U*cap B (B+1/15))+1/200) :=
    paired_area h.back_int (by linarith : B ≤ B+1/15) (fun _ ht => h.paired_cap ht)
  have h₀ : 0 < cap B T := by unfold cap T;linarith
  have hk : 0 < U*(979/1000) := by positivity
  have h₂ : (∫ t in Ici T, back P a b t) ≤ (U*cap B T)^2/(2*(U*(979/1000))) := by
    apply mass_bound h.back_int.integrableOn (mul_pos hU h₀).le hk
    intro x hx he
    have hh : back P a b x ≤ U*cap B x :=
      (h.back_limit (by linarith only [hB,hT,hx]) he).2 (hT.trans hx)
    exact hh.trans (le_of_eq (by unfold cap;ring))
  have eq : (U*cap B T)^2/(2*(U*(979/1000))) = U*(cap B T)^2/(2*(979/1000)) := by
    field_simp
  change (∫ t in Ici B, back P a b t) ≤ 523/1000*U+1/3000
  rw [side_split h.back_int.integrableOn (by linarith : B ≤ T)]
  rw [eq] at h₂
  refine (add_le_add h₁ h₂).trans ?_
  unfold cap T
  ring_nf
  linarith only [hU]

end PentMix.Table.Eight
