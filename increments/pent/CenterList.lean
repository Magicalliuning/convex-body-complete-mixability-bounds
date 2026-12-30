import AreaFlux
import SkipContinuous

/-! Area, first moments and centering on the closure of the ordered family. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace PentMix.Table.Vary

variable {P : Set E} {p q : Corners} {F : C(E,ℝ)} {n : ℕ}

def unitTest : C(E,ℝ) := ContinuousMap.const E 1
def area (p : Corners) := score unitTest p
def momentVec (p : Corners) : E := WithLp.toLp 2 (fun i => score (coord i) p)
def center (p : Corners) := (area p)⁻¹ • momentVec p
def centered (p : Corners) := shiftBy p (center p)

lemma area_eq (hp : IsPentagon P) (h : Rim.ordered P p) : area p = volume.real P := by
  have he : area p = ∫ x in P, unitTest x := (h.integral_fan hp unitTest).symm
  rw [he]
  simp [unitTest]

lemma area_fan (p : Corners) :
    area p = twice (p 0) (p 1) (p 2) (p 3) (p 4) * volume.real S := by
  simp only [area,score,piece,unitTest,tri,ContinuousMap.const_apply,integral_const,
    measureReal_restrict_apply_univ,smul_eq_mul,mul_one,twice]
  ring

lemma area_pos_of_ordered (ho : ordered p) : 0 < area p := by
  obtain ⟨hp,hc⟩ := valid_body ho
  rw [area_eq hp hc]
  exact ENNReal.toReal_pos (area_pos hp).ne' hp.1.measure_lt_top.ne

lemma vector_eq (hp : IsPentagon P) (h : Rim.ordered P p) (i : Fin 2) :
    score (coord i) p = area p * centroid P i := by
  rw [area_eq hp h,mean_coord hp i]
  exact (h.integral_fan hp (coord i)).symm

lemma center_eq (hp : IsPentagon P) (h : Rim.ordered P p) : center p = centroid P := by
  have hl : 0 < area p := by
    rw [area_eq hp h]
    exact ENNReal.toReal_pos (area_pos hp).ne' hp.1.measure_lt_top.ne
  ext i
  change (area p)⁻¹ * score (coord i) p = _
  rw [vector_eq hp h,inv_mul_cancel_left₀ hl.ne']

lemma centered_valid (ho : ordered p) : centered p ∈ family := by
  obtain ⟨hp,hc⟩ := valid_body ho
  exact ⟨p,ho,by rw [adjusted,centered,Rim.mean_eq hp hc,center_eq hp hc]⟩

lemma area_cont : Continuous area := cont_score unitTest

lemma moment_cont : Continuous momentVec := by
  have he : momentVec = fun p => Normalize.xy (score (coord 0) p) (score (coord 1) p) := by
    funext q; ext i;fin_cases i <;> rfl
  rw [he]
  exact Skip.cont_xy (cont_score _) (cont_score _)

lemma center_cont (hp : area p ≠ 0) : ContinuousAt center p :=
  (area_cont.continuousAt.inv₀ hp).smul moment_cont.continuousAt

lemma centered_cont (hp : area p ≠ 0) : ContinuousAt centered p := by
  refine continuousAt_pi.mpr fun i => ?_
  exact (continuous_apply i).continuousAt.sub (center_cont hp)

def admissible : Set Corners := closure {p | ordered p}

theorem center_limit (hp : p ∈ admissible) (ha : area p ≠ 0) :
    centered p ∈ closure family := by
  rw [mem_closure_iff]
  intro U ho hu
  have hm : p ∈ interior (centered ⁻¹' U) :=
    mem_interior_iff_mem_nhds.mpr ((centered_cont ha) (ho.mem_nhds hu))
  obtain ⟨r,hr,hr'⟩ := mem_closure_iff.mp hp _ isOpen_interior hm
  exact ⟨centered r,(show r ∈ centered ⁻¹' U from interior_subset hr),centered_valid hr'⟩

lemma det_shift (a b c o : E) : det (a-o) (b-o) (c-o) = det a b c := by
  simp only [det,PiLp.sub_apply]
  ring

lemma ordered_shift (ho : ordered p) (o : E) : ordered (shiftBy p o) := by
  unfold ordered at *
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [shiftBy,det_shift] <;> exact (by
      first | exact ho.abc | exact ho.abd | exact ho.abe | exact ho.acd | exact ho.ace |
        exact ho.ade | exact ho.bcd | exact ho.bce | exact ho.bde | exact ho.cde)

theorem admissible_of_limit (hp : p ∈ closure family) : p ∈ admissible := by
  refine closure_mono ?_ hp
  rintro _ ⟨q,hq,rfl⟩
  exact ordered_shift hq _

theorem centered_moment (hp : p ∈ closure family) (i : Fin 2) : score (coord i) p = 0 := by
  have hh : family ⊆ {q | score (coord i) q = 0} := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨hk,hc⟩ := valid_body hq
    rw [mem_ofPred_eq,score_eq hk hc]
    have hi : IntegrableOn (coord i) (polygon q) volume :=
      (coord i).continuous.continuousOn.integrableOn_compact hk.1
    change (∫ x in polygon q, coord i x - centroid (polygon q) i) = 0
    rw [integral_sub hi (integrableOn_const hk.1.measure_lt_top.ne),setIntegral_const,
      smul_eq_mul,← mean_coord hk i,sub_self]
  exact closure_minimal hh (isClosed_eq (cont_score _) continuous_const) hp

lemma minor_nn (hp : p ∈ admissible) (i j k : Fin 5)
    (h : ∀ x, ordered x → 0 < det (x i) (x j) (x k)) :
    0 ≤ det (p i) (p j) (p k) := by
  have hc : Continuous (fun x : Corners => det (x i) (x j) (x k)) := by
    unfold det;fun_prop
  exact closure_minimal (fun x hx => (h x hx).le)
    (isClosed_le continuous_const hc) hp

lemma Worst.positive (h : Worst n F p) : 0 < area p := by
  obtain ⟨r,ho,_,_⟩ := h.approx isOpen_univ (mem_univ _)
  have hr := area_pos_of_ordered ho
  rw [area_fan] at hr
  have ht := (valid_body ho).2.twice_pos
  have hS : 0 < volume.real S := pos_of_mul_pos_right hr ht.le
  have hq := admissible_of_limit h.limit
  have h₁ := minor_nn hq 0 1 2 (fun _ hx => (valid_body hx).2.abc)
  have h₂ := minor_nn hq 0 2 3 (fun _ hx => (valid_body hx).2.acd)
  have h₃ := minor_nn hq 0 3 4 (fun _ hx => (valid_body hx).2.ade)
  rw [area_fan]
  apply mul_pos _ hS
  unfold twice
  by_contra! he
  have hn := h.neg
  unfold score piece at hn
  rw [show det (p 0) (p 1) (p 2) = 0 by linarith only [h₁,h₂,h₃,he],
    show det (p 0) (p 2) (p 3) = 0 by linarith only [h₁,h₂,h₃,he],
    show det (p 0) (p 3) (p 4) = 0 by linarith only [h₁,h₂,h₃,he]] at hn
  simp at hn

lemma Worst.offset (h : Worst n F p) : center p = 0 := by
  ext i
  change (area p)⁻¹ * score (coord i) p = 0
  rw [centered_moment h.limit i,mul_zero]

end PentMix.Table.Vary
