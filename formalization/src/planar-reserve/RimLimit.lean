import RimAssembly

/- Approximate the gauge by finitely many supporting forms. We shrink
   the tests first, so they are valid on the entire outer polygon. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace GaugePlane.Rim

variable {p : V → ℝ}

def evenPart (p : V → ℝ) (x : V) := (p x + p (-x))/2

theorem even_sym (p : V → ℝ) (x : V) : evenPart p (-x) = evenPart p x := by
  simp only [evenPart,neg_neg,add_comm]

theorem even_body (p : V → ℝ) : body (evenPart p) = body p := by
  ext x
  change evenPart p x + evenPart p (-x) ≤ 2 ↔ p x + p (-x) ≤ 2
  rw [even_sym,evenPart]
  constructor <;> intro h <;> linarith

theorem even_shape (hp : Shape p) : Shape (evenPart p) := by
  refine ⟨(hp.cont.add (hp.cont.comp continuous_neg)).div_const 2,?_,?_,?_,?_⟩
  · exact fun x => div_nonneg (add_nonneg (hp.nn x) (hp.nn _)) (by norm_num)
  · intro x y
    unfold evenPart
    rw [neg_add]
    linarith only [hp.add x y,hp.add (-x) (-y)]
  · intro r hr x
    unfold evenPart
    rw [← smul_neg,hp.hom hr,hp.hom hr]
    ring
  · obtain ⟨R,hR,hr⟩ := hp.bound
    exact ⟨2*R,by positivity,fun x => by
      unfold evenPart
      linarith only [hr x,mul_nonneg hR.le (hp.nn (-x))]⟩

theorem even_poly (P : Polygon p) : Nonempty (Polygon (evenPart p)) := by
  classical
  let L (v : Form × Form) : Form := (1/2:ℝ) • (v.1-v.2)
  let S := (P.faces ×ˢ P.faces).image L
  have he (a b : Form) (x : V) : L (a,b) x = (a x + b (-x))/2 := by
    simp [L]
    ring
  refine ⟨even_shape P.geom,S,?_,?_⟩
  · intro c hc x
    obtain ⟨⟨a,b⟩,h,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
    rw [he,evenPart]
    exact div_le_div_of_nonneg_right (add_le_add (P.minor _ ha x) (P.minor _ hb (-x)))
      (by norm_num)
  · intro x
    obtain ⟨a,ha,ea⟩ := P.attain x
    obtain ⟨b,hb,eb⟩ := P.attain (-x)
    exact ⟨L (a,b),Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,
      by rw [he,ea,eb,evenPart]⟩

theorem polygon_bound (P : Polygon p) {f : V → ℝ}
    (hc : Continuous f) (hf : TripleTest (body p) f) :
    (∫ x, f ((1/2:ℝ) • x) ∂uniformOn (body p)) ≤ 8 * ∫ x, f x ∂uniformOn (body p) := by
  have h := poly_bound (even_poly P).some (even_sym p) hc
  rw [even_body] at h
  exact h hf

theorem shrink_bound (hp : Shape p) {f : V → ℝ}
    (hc : Continuous f) (hf : TripleTest (body p) f)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    (∫ x, f (r • (1/2:ℝ) • x) ∂uniformOn (body p)) ≤
      8 * ∫ x, f (r • x) ∂uniformOn (body p) := by
  obtain ⟨q,hq⟩ := hp.sequence
  have h₁ := hq.normalized (fun x => f (r • (1/2:ℝ) • x)) (by fun_prop)
  have h₂ := hq.normalized (fun x => f (r • x)) (by fun_prop)
  apply le_of_tendsto_of_tendsto h₁ (h₂.const_mul 8)
  filter_upwards [ratio_tendsto.eventually_const_lt hr'] with n hn
  have sub (x : V) (hx : x ∈ body (q n)) : r • x ∈ body p := by
    change p (r • x) + p (-(r • x)) ≤ 2
    rw [← smul_neg,hp.hom hr,hp.hom hr]
    have hle (z : V) : r * p z ≤ q n z :=
      (mul_le_mul_of_nonneg_right hn.le (hp.nn z)).trans (hq.squeeze n z).1
    exact (add_le_add (hle x) (hle (-x))).trans hx
  apply polygon_bound (hq.polys n).some (f := fun x => f (r • x)) (by fun_prop)
  intro x hx y hy z hz he
  exact hf _ (sub x hx) _ (sub y hy) _ (sub z hz) (by rw [← smul_add,← smul_add,he,smul_zero])

theorem shape_bound (hp : Shape p) (f : BoundedContinuousFunction V ℝ)
    (hf : TripleTest (body p) f) :
    (∫ x, f ((1/2:ℝ) • x) ∂uniformOn (body p)) ≤ 8 * ∫ x, f x ∂uniformOn (body p) := by
  have := hp.prob
  have hc (t : ℝ) :
      Continuous (fun r : ℝ => ∫ x, f (r • t • x) ∂uniformOn (body p)) := by
    apply continuous_of_dominated (bound := fun _ => ‖f‖)
    · exact fun r => (show Continuous (fun x => f (r • t • (x:V))) by fun_prop).aestronglyMeasurable
    · exact fun r => Eventually.of_forall (fun x => f.norm_coe_le_norm _)
    · exact integrable_const _
    · exact Eventually.of_forall (fun x => by fun_prop)
  have h₁ := ((hc (1/2)).tendsto 1).comp ratio_tendsto
  have h₂ := ((hc 1).tendsto 1).comp ratio_tendsto
  simp only [Function.comp_def,one_smul] at h₁ h₂
  exact le_of_tendsto_of_tendsto' h₁ (h₂.const_mul 8) fun n =>
    shrink_bound hp f.continuous hf (le_trans (by norm_num) (ratio_bounds n).1) (ratio_bounds n).2

theorem area_bound {C : Set V} (hc : IsCompact C) (hv : Convex ℝ C)
    (hi : (interior C).Nonempty) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (f : BoundedContinuousFunction V ℝ) (hf : TripleTest C f) :
    (∫ x, f ((1/2:ℝ) • x) ∂uniformOn C) ≤ 8 * ∫ x, f x ∂uniformOn C := by
  obtain ⟨x,hx⟩ := hi
  have he : Neg.neg ⁻¹' C = C := Set.ext fun y => (hs y).symm
  have hx' : -x ∈ interior C := by
    rw [← he]
    exact preimage_interior_subset_interior_preimage continuous_neg (by simpa)
  have h₀ : (0:V) ∈ interior C := by simpa using hv.interior.midpoint_mem hx hx'
  have eq : body (gauge C) = C := by
    rw [← unit_eq (gauge_neg (fun y hy => (hs y).mp hy))]
    ext y
    exact (gauge_le_one_iff_mem_closure hv (mem_interior_iff_mem_nhds.mp h₀)).trans
      (by rw [hc.isClosed.closure_eq])
  have ht := shape_bound (shape_gauge hc hv h₀) f
  rw [eq] at ht
  exact ht hf

end GaugePlane.Rim
