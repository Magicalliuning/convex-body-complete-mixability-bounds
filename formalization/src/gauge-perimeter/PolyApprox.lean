import PlaneFaces

/- Inner approximation of the functional by finitely many supporting
   linear forms. The associated area domains approximate from outside. -/
noncomputable section
open Set
namespace GaugePlane

variable {p : V → ℝ} {u : ℝ}

namespace Shape

theorem support (hp : Shape p) {x : V} (hx : x ≠ 0) :
    ∃ a : Form, (∀ v, a v ≤ p v) ∧ a x = p x := by
  let f : V →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton x (p x) hx
  have hf : ∀ y : f.domain, f y ≤ p y := by
    rintro ⟨y,hy⟩
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [LinearPMap.mkSpanSingleton'_apply]
    simp only [smul_eq_mul,RingHom.id_apply]
    rcases le_total 0 r with hr | hr
    · exact (hp.hom hr x).symm.le
    · exact (mul_nonpos_of_nonpos_of_nonneg hr (hp.nn x)).trans (hp.nn _)
  obtain ⟨a,ha,hm⟩ := exists_extension_of_le_sublinear f p (fun _ hr => hp.hom hr.le) hp.add hf
  refine ⟨a,hm,?_⟩
  have hx' : x ∈ f.domain := Submodule.mem_span_singleton_self _
  have he := ha ⟨x,hx'⟩
  rw [LinearPMap.mkSpanSingleton'_apply_self] at he
  exact he

theorem finite_support (hp : Shape p) (hu : u < 1) :
    ∃ s : Finset Form, s.Nonempty ∧ (∀ a ∈ s, ∀ x, a x ≤ p x) ∧
      ∀ x, ∃ a ∈ s, u * p x ≤ a x := by
  classical
  let F := {a : Form | ∀ x, a x ≤ p x}
  let U (a : Form) := {x | u * p x < a x}
  have ho (a : Form) (_ : a ∈ F) : IsOpen (U a) :=
    isOpen_lt (continuous_const.mul hp.cont) a.continuous_of_finiteDimensional
  have hc : Metric.sphere (0:V) 1 ⊆ ⋃ a ∈ F, U a := by
    intro x hx
    have hn : x ≠ 0 := by
      rintro rfl
      simp at hx
    obtain ⟨a,ha,hax⟩ := hp.support hn
    refine mem_iUnion₂.mpr ⟨a,ha,?_⟩
    change u * p x < a x
    rw [hax]
    exact mul_lt_of_lt_one_left (hp.pos hn) hu
  obtain ⟨b,hb,hf,hcov⟩ := (isCompact_sphere (0:V) 1).elim_finite_subcover_image ho hc
  refine ⟨insert 0 hf.toFinset,Finset.insert_nonempty _ _,?_,?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | h
    · exact hp.nn
    · exact hb (hf.mem_toFinset.mp h)
  · intro x
    by_cases hn : x = 0
    · exact ⟨0,Finset.mem_insert_self _ _,by simp [hn,hp.at_zero]⟩
    have hnorm := norm_pos_iff.mpr hn
    have hm : ‖x‖⁻¹ • x ∈ Metric.sphere (0:V) 1 := by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul_of_nonneg (by positivity),
        inv_mul_cancel₀ hnorm.ne']
    obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (hcov hm)
    refine ⟨a,Finset.mem_insert_of_mem (hf.mem_toFinset.mpr ha),?_⟩
    change u * p (‖x‖⁻¹ • x) < a (‖x‖⁻¹ • x) at hx
    rw [hp.hom (inv_pos.mpr hnorm).le, map_smul,smul_eq_mul,mul_left_comm] at hx
    exact (lt_of_mul_lt_mul_left hx (inv_pos.mpr hnorm).le).le

theorem approximate (hp : Shape p) (hu : 0 < u) (hu' : u < 1) :
    ∃ q : V → ℝ, Nonempty (Polygon q) ∧ ∀ x, u * p x ≤ q x ∧ q x ≤ p x := by
  obtain ⟨s,hs,hs₁,hs₂⟩ := hp.finite_support hu'
  let q (x : V) := s.sup' hs (fun a => a x)
  have h₁ (a : Form) (ha : a ∈ s) (x : V) : a x ≤ q x :=
    Finset.le_sup' (fun a : Form => a x) ha
  have h₂ (x : V) : ∃ a ∈ s, a x = q x := by
    obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_sup' hs (fun a => a x)
    exact ⟨a,ha,he.symm⟩
  have hlo (x : V) : u * p x ≤ q x := by
    obtain ⟨a,ha,he⟩ := hs₂ x
    exact he.trans (h₁ a ha x)
  have hhi (x : V) : q x ≤ p x := Finset.sup'_le hs _ (fun a ha => hs₁ a ha x)
  refine ⟨q,⟨⟨?_,s,h₁,h₂⟩⟩,fun x => ⟨hlo x,hhi x⟩⟩
  constructor
  · exact Continuous.finset_sup'_apply (f := fun a : Form => ⇑a) hs
      (fun a _ => a.continuous_of_finiteDimensional)
  · exact fun x => (mul_nonneg hu.le (hp.nn x)).trans (hlo x)
  · intro x y
    obtain ⟨a,ha,he⟩ := h₂ (x+y)
    rw [← he,map_add]
    exact add_le_add (h₁ a ha x) (h₁ a ha y)
  · intro r hr x
    apply le_antisymm
    · obtain ⟨a,ha,he⟩ := h₂ (r • x)
      rw [← he,map_smul,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h₁ a ha x) hr
    · obtain ⟨a,ha,he⟩ := h₂ x
      rw [← he,← smul_eq_mul,← map_smul]
      exact h₁ a ha _
  · obtain ⟨R,hR,h⟩ := hp.bound
    refine ⟨R/u,div_pos hR hu,fun x => (h x).trans ?_⟩
    rw [div_mul_eq_mul_div,le_div_iff₀ hu]
    linarith only [mul_le_mul_of_nonneg_left (hlo x) hR.le]

end Shape
end GaugePlane
