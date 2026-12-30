import StationaryEdges

/-! A flat consecutive triple can be treated by deleting its middle vertex
before passing to the limit. Every approximant then has four genuine corners. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace PentMix.Table.Vary

variable {p : Corners} {n : ℕ} {F : C(E,ℝ)}

def erase (p : Corners) : Corners := ![p 0,p 2,p 3,p 4,p 4]

lemma erase_cont : Continuous erase := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply 2
  · exact continuous_apply 3
  · exact continuous_apply 4
  · exact continuous_apply 4

lemma erase_formula (p : Corners) (F : C(E,ℝ)) :
    score F (erase p) = piece F (p 0) (p 2) (p 3) + piece F (p 0) (p 3) (p 4) := by
  change piece F (p 0) (p 2) (p 3) + piece F (p 0) (p 3) (p 4) + piece F (p 0) (p 4) (p 4) = _
  rw [show piece F (p 0) (p 4) (p 4)=0 by simp [piece,det],add_zero]

lemma erase_flat (hf : det (p 0) (p 1) (p 2) = 0) (F : C(E,ℝ)) :
    score F (erase p) = score F p := by
  rw [erase_formula,score,show piece F (p 0) (p 1) (p 2) = 0 by rw [piece,hf,zero_mul],zero_add]

lemma rotate_cont : Continuous rotate := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 1
  · exact continuous_apply 2
  · exact continuous_apply 3
  · exact continuous_apply 4
  · exact continuous_apply 0

lemma rotate_score (F : C(E,ℝ)) (p : Corners) : score F (rotate p) = score F p := by
  rw [score_lines,score_lines]
  change boundary (line F) (p 1) (p 2) (p 3) (p 4) (p 0) = _
  unfold boundary
  ring

lemma rotate_admissible (h : p ∈ admissible) : rotate p ∈ admissible := by
  rw [admissible,mem_closure_iff]
  intro U ho hu
  obtain ⟨r,hr,hr'⟩ := mem_closure_iff.mp h _ (ho.preimage rotate_cont) hu
  exact ⟨rotate r,hr,rotate_order hr'⟩

structure LimitFailure (n : ℕ) (F : C(E,ℝ)) (p : Corners) : Prop where
  valid : Global n F
  member : p ∈ admissible
  positive : 0 < area p
  zero : ∀ i, score (coord i) p = 0
  negative : score F p < 0

lemma Critical.limit_failure (h : Critical n F p) : LimitFailure n F p :=
  ⟨h.valid,admissible_of_limit h.limit,h.positive,centered_moment h.limit,h.negative⟩

lemma LimitFailure.next (h : LimitFailure n F p) : LimitFailure n F (rotate p) := by
  refine ⟨h.valid,rotate_admissible h.member,?_,?_,?_⟩
  · rw [area,rotate_score]
    exact h.positive
  · intro i
    rw [rotate_score]
    exact h.zero _
  · rw [rotate_score]
    exact h.negative

def QuadTest (n : ℕ) :=
  ∀ p : Corners, ordered p → ∀ F, Global n F → 0 ≤ score F (centered (erase p))

lemma LimitFailure.first (h : LimitFailure n F p) (hq : QuadTest n) :
    0 < det (p 0) (p 1) (p 2) := by
  have h₀ := minor_nn h.member 0 1 2 (fun _ hx => (valid_body hx).2.abc)
  refine h₀.lt_of_ne fun he => ?_
  have hw : area (erase p) = area p := erase_flat he.symm unitTest
  have hz : center (erase p) = 0 := by
    ext i
    change (area (erase p))⁻¹ * score (coord i) (erase p) = 0
    rw [erase_flat he.symm,h.zero,mul_zero]
  have hc : centered (erase p) = erase p := by
    funext i
    rw [centered,shiftBy,hz,sub_zero]
  have hm : ContinuousAt (fun q => score F (centered (erase q))) p :=
    (cont_score F).continuousAt.comp ((centered_cont (p:=erase p) (by rw [hw];exact h.positive.ne')).comp
      erase_cont.continuousAt)
  have hn : score F (centered (erase p)) < 0 := by rw [hc,erase_flat he.symm];exact h.negative
  have hn' : p ∈ interior {q | score F (centered (erase q)) < 0} :=
    mem_interior_iff_mem_nhds.mpr (hm.eventually_lt continuousAt_const hn)
  obtain ⟨q,hq',ho⟩ := mem_closure_iff.mp h.member _ isOpen_interior hn'
  have hu : q ∈ {x | score F (centered (erase x)) < 0} := interior_subset hq'
  exact (not_lt.mpr (hq q ho F h.valid)) hu

lemma fifth_minor {a b c d e : E} (habc : 0 < det a b c) (hbcd : 0 < det b c d)
    (hcde : 0 < det c d e) (hdea : 0 < det d e a) (heab : 0 < det e a b)
    (hace : 0 ≤ det a c e) (hbce : 0 ≤ det b c e) (habd : 0 ≤ det a b d) :
    0 < det a b d := by
  refine habd.lt_of_ne (fun hh => ?_)
  have hn : a ≠ b := by
    intro he
    rw [he] at habc
    simp [det] at habc
  obtain ⟨t,ht⟩ := flat_parameter hn hh.symm
  have eq (u v : E) : det u v d = (1-t)*det u v a+t*det u v b := by
    rw [ht,det_combo _ _ _ _ _ _ (by ring)]
  have ht₁ : 0 < 1-t := by
    rw [eq,show det b c b=0 by simp [det],mul_zero,add_zero,det_next a b c] at hbcd
    exact pos_of_mul_pos_left hbcd habc.le
  have ht₀ : 0 < t := by
    rw [← det_next d e a,eq,show det e a a=0 by simp [det],mul_zero,zero_add] at hdea
    exact pos_of_mul_pos_left hdea heab.le
  have h₁ : det e c a = -det a c e := by unfold det;ring
  have h₂ : det e c b = -det b c e := by unfold det;ring
  rw [det_next e c d,eq,h₁,h₂] at hcde
  linarith only [hcde,mul_nonneg ht₁.le hace,mul_nonneg ht₀.le hbce]

lemma LimitFailure.third (h : LimitFailure n F p) (hq : QuadTest n) :
    0 < det (p 0) (p 1) (p 3) := by
  exact fifth_minor (h.first hq) (h.next.first hq) (h.next.next.first hq)
    (h.next.next.next.first hq) (h.next.next.next.next.first hq)
    (minor_nn h.member 0 2 4 (fun _ hx => (valid_body hx).2.ace))
    (minor_nn h.member 1 2 4 (fun _ hx => (valid_body hx).2.bce))
    (minor_nn h.member 0 1 3 (fun _ hx => (valid_body hx).2.abd))

theorem LimitFailure.strict (h : LimitFailure n F p) (hq : QuadTest n) : ordered p := by
  have rot (x y z : E) (hh : 0 < det z x y) : 0 < det x y z := by
    rw [det_next z x y]
    exact hh
  have rot' (x y z : E) (hh : 0 < det y z x) : 0 < det x y z := by
    rw [det_next x y z] at hh
    exact hh
  exact ⟨h.first hq,h.third hq,rot _ _ _ (h.next.next.next.next.first hq),
    rot' _ _ _ (h.next.next.third hq),
    rot _ _ _ (h.next.next.next.next.third hq),rot' _ _ _ (h.next.next.next.first hq),
    h.next.first hq,h.next.third hq,rot' _ _ _ (h.next.next.next.third hq),h.next.next.first hq⟩

end PentMix.Table.Vary
