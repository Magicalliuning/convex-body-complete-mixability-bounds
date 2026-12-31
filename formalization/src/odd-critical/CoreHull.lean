import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The graph estimate of item 21 in variable dimension d+1. The graph measure can be
singular. We use its closed convex hull, so no atomic approximation is needed. -/
noncomputable section
open Set MeasureTheory
namespace OddCritical

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {S : Set (Point d)} {g : Point d → ℝ} {D : ℝ}

/-- Defect measured on arbitrary chords. -/
def ChordBound (S : Set (Point d)) (g : Point d → ℝ) (D : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    a * g x + b * g y ≤ g (a • x + b • y) + D

/-- Double the parameter on the worse half of a chord. The defect at a maximum
on that chord is at most half of itself plus half of the midpoint defect. -/
theorem chord_of_mid (hs : Convex ℝ S) (hg : Continuous g)
    (hm : ∀ x ∈ S, ∀ y ∈ S,
      g x + g y ≤ 2 * g ((1/2 : ℝ) • x + (1/2 : ℝ) • y) + D) :
    ChordBound S g D := by
  intro x hx y hy a b ha hb hab
  let l (t : ℝ) := (1-t) • x + t • y
  let e (t : ℝ) := (1-t)*g x + t*g y - g (l t)
  have hc : Continuous e := by unfold e l; fun_prop
  have hl (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : l t ∈ S :=
    hs hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  obtain ⟨t,⟨ht₀,ht₁⟩,ht⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) hc.continuousOn
  have hmax : e t ≤ D := by
    by_cases h : 2*t ≤ 1
    · have hu : 2*t ∈ Icc (0:ℝ) 1 := ⟨by positivity,h⟩
      have H := hm x hx (l (2*t)) (hl _ hu)
      have E : (1/2 : ℝ) • x + (1/2 : ℝ) • l (2*t) = l t := by
        unfold l
        module
      rw [E] at H
      have He : e (2*t) ≤ e t := ht hu
      unfold e at He ⊢
      linarith only [He,H]
    · have hu : 2*t-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
      have H := hm (l (2*t-1)) (hl _ hu) y hy
      have E : (1/2 : ℝ) • l (2*t-1) + (1/2 : ℝ) • y = l t := by
        unfold l
        module
      rw [E] at H
      have He : e (2*t-1) ≤ e t := ht hu
      unfold e at He ⊢
      linarith only [He,H]
  have he : e b ≤ D := (ht (show b ∈ Icc (0:ℝ) 1 from ⟨hb,by linarith⟩)).trans hmax
  unfold e l at he
  rw [show 1-b = a by linarith] at he
  linarith only [he]

/-- Passing from one vertex to a segment costs at most one more defect. -/
private lemma small_hull (hs : Convex ℝ S) (hD : 0 ≤ D) (hg : ChordBound S g D)
    (s : Finset ((Point d) × ℝ))
    (h : ∀ z ∈ s, z.1 ∈ S ∧ z.2 ≤ g z.1) :
    ∀ z ∈ convexHull ℝ (s : Set ((Point d) × ℝ)),
      z.1 ∈ S ∧ z.2 ≤ g z.1 + s.card * D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx' := h x (Finset.mem_insert_self _ _)
    have h' : ∀ z ∈ s, z.1 ∈ S ∧ z.2 ≤ g z.1 :=
      fun z hz => h z (Finset.mem_insert_of_mem hz)
    intro z hz
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp at hz
      subst z
      exact ⟨hx'.1,hx'.2.trans (le_add_of_nonneg_right (by positivity))⟩
    rw [Finset.coe_insert,convexHull_insert (Finset.coe_nonempty.mpr hne),
      mem_convexJoin] at hz
    obtain ⟨u,hu,y,hy,a,b,ha,hb,hab,rfl⟩ := hz
    rw [mem_singleton_iff] at hu
    subst u
    obtain ⟨hy',hy''⟩ := ih h' y hy
    refine ⟨hs hx'.1 hy' ha hb hab,?_⟩
    change a*x.2 + b*y.2 ≤ g (a • x.1 + b • y.1) + _ * D
    rw [Finset.card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
    have hbd : b * (s.card * D) ≤ s.card * D :=
      mul_le_of_le_one_left (by positivity) (by linarith only [ha,hab])
    linarith only [hbd,mul_le_mul_of_nonneg_left hx'.2 ha,
      mul_le_mul_of_nonneg_left hy'' hb,hg _ hx'.1 _ hy' a b ha hb hab]

lemma compact_integrable {F : Type} [NormedAddCommGroup F]
    {μ : Measure (Point d)} [IsFiniteMeasure μ] (hc : IsCompact S)
    (hs : ∀ᵐ x ∂μ, x ∈ S) {f : Point d → F} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨c,hc'⟩ := hc.bddAbove_image hf.norm.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable c
    (hs.mono fun x hx => hc' ⟨x,hx,rfl⟩)

/-- Carathéodory on (x,g x), then passage to the closed hull.
The graph lies in dimension d+1, so at most d+2 vertices are needed. -/
theorem chord_integral {μ : Measure (Point d)} [IsProbabilityMeasure μ]
    (hc : IsCompact S) (hv : Convex ℝ S) (hs : ∀ᵐ x ∂μ, x ∈ S)
    (hz : (∫ x, x ∂μ) = 0) (hg : Continuous g) (hD : 0 ≤ D)
    (he : ChordBound S g D) : (∫ x, g x ∂μ) ≤ g 0 + ((d : ℝ) + 2) * D := by
  let G := (fun x => (x,g x)) '' S
  let U := {z : Point d × ℝ | z.2 ≤ g z.1 + ((d : ℝ) + 2) * D}
  have hu : IsClosed U := isClosed_le continuous_snd ((hg.comp continuous_fst).add continuous_const)
  have hsub : convexHull ℝ G ⊆ U := by
    intro z hz
    rw [convexHull_eq_union] at hz
    simp only [mem_iUnion,exists_prop] at hz
    obtain ⟨s,hsg,ha,hz⟩ := hz
    have hh : ∀ y ∈ s, y.1 ∈ S ∧ y.2 ≤ g y.1 := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := hsg hy
      exact ⟨hx,le_rfl⟩
    have hw := (small_hull hv hD he s hh z hz).2
    have hcard : s.card ≤ d + 2 := by
      have h := ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      simpa only [Fintype.card_coe,Point,Module.finrank_prod,finrank_euclideanSpace_fin,
        Module.finrank_self] using h
    exact hw.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hcard : (s.card : ℝ) ≤ (d : ℝ) + 2) hD) _)
  have hx : Integrable (fun x => x) μ := compact_integrable hc hs continuous_id
  have hy := compact_integrable hc hs hg
  have hmem : (∫ x, (x,g x) ∂μ) ∈ closure (convexHull ℝ G) :=
    (convex_convexHull ℝ G).closure.integral_mem isClosed_closure
      (hs.mono fun x hx' => subset_closure (subset_convexHull ℝ G ⟨x,hx',rfl⟩))
      (hx.prodMk hy)
  rw [integral_pair hx hy,hz] at hmem
  exact closure_minimal hsub hu hmem

end OddCritical
