import PentagonCycle

/-! Exact fan decomposition at a pentagon vertex. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table
variable {P : Set E} {a b c d e : E}

theorem Cycle.next (h : Cycle P a b c d e) : Cycle P b c d e a := by
  have rot (x y : E) (hp : 0 < det a x y) : 0 < det x y a := by rwa [det_next]
  refine ⟨?_,h.bcd,h.bce,rot _ _ h.abc,h.bde,rot _ _ h.abd,rot _ _ h.abe,
    h.cde,rot _ _ h.acd,rot _ _ h.ace,rot _ _ h.ade⟩
  rw [h.vertices]
  ext x
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

theorem Cycle.mem (h : Cycle P a b c d e) : a ∈ P :=
  (show a ∈ P.extremePoints ℝ by rw [h.vertices]; simp).1

lemma det_combo (a b x y : E) (u v : ℝ) (huv : u+v=1) :
    det a b (u • x + v • y) = u * det a b x + v * det a b y := by
  have hv : v = 1-u := by linarith
  rw [hv]
  simp only [det,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma Cycle.left (h : Cycle P a b c d e) (hp : IsPentagon P) {x : E} (hx : x ∈ P) :
    0 ≤ det a b x := by
  have he : P.extremePoints ℝ ⊆ {y | 0 ≤ det a b y} := by
    rw [h.vertices]
    intro y hy
    simp only [mem_insert_iff,mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · simp [det]
    · simp [det]
    · exact h.abc.le
    · exact h.abd.le
    · exact h.abe.le
  have hc : Convex ℝ {y | 0 ≤ det a b y} := by
    intro y hy z hz u v hu hv huv
    change 0 ≤ det a b (u • y + v • z)
    rw [det_combo _ _ _ _ _ _ huv]
    exact add_nonneg (mul_nonneg hu hy) (mul_nonneg hv hz)
  rw [← hp.hull] at hx
  exact convexHull_min he hc hx

lemma Cycle.ae_left (h : Cycle P a b c d e) (hp : IsPentagon P) :
    ∀ᵐ x ∂volume.restrict P, 0 < det a b x := by
  filter_upwards [ae_restrict_mem hp.1.measurableSet, ae_restrict_of_ae (ae_det_ne h.abc.ne')]
    with x hx hn
  exact lt_of_le_of_ne (h.left hp hx) hn.symm

lemma cell_pos {p q r x : E} (h : 0 < det p q r) :
    x ∈ cell p q r ↔ 0 ≤ det q r x ∧ 0 ≤ det r p x ∧ 0 ≤ det p q x := by
  rw [mem_cell h.ne',le_div_iff₀ h,le_div_iff₀ h,le_div_iff₀ h,zero_mul]

lemma Cycle.fan_ae (h : Cycle P a b c d e) (hp : IsPentagon P) :
    ∀ᵐ x ∂volume.restrict P,
      (x ∈ cell a b c ∧ x ∉ cell a c d ∧ x ∉ cell a d e) ∨
      (x ∉ cell a b c ∧ x ∈ cell a c d ∧ x ∉ cell a d e) ∨
      (x ∉ cell a b c ∧ x ∉ cell a c d ∧ x ∈ cell a d e) := by
  filter_upwards [h.ae_left hp, h.next.ae_left hp, h.next.next.ae_left hp,
    h.next.next.next.ae_left hp, h.next.next.next.next.ae_left hp,
    ae_restrict_of_ae (ae_det_ne h.acd.ne'), ae_restrict_of_ae (ae_det_ne h.ade.ne')]
      with x hab hbc hcd hde hea hac had
  rw [cell_pos h.abc,cell_pos h.acd,cell_pos h.ade,det_swap a c x,det_swap a d x]
  rcases lt_or_gt_of_ne hac with ac|ac
  · have ad : det a d x < 0 := by
      have eq : det a b d * det a c x =
          det a c d * det a b x + det a b c * det a d x := by unfold det; ring
      by_contra! ne
      linarith only [eq,mul_neg_of_pos_of_neg h.abd ac,mul_pos h.acd hab,
        mul_nonneg h.abc.le ne]
    exact Or.inl ⟨⟨hbc.le,(neg_pos.mpr ac).le,hab.le⟩,
      fun he => ac.not_ge he.2.2, fun he => ad.not_ge he.2.2⟩
  · have hc : ¬0 ≤ -det a c x := (neg_neg_of_pos ac).not_ge
    rcases lt_or_gt_of_ne had with ad|ad
    · exact Or.inr (Or.inl ⟨fun he => hc he.2.1,⟨hcd.le,(neg_pos.mpr ad).le,ac.le⟩,
        fun he => ad.not_ge he.2.2⟩)
    · exact Or.inr (Or.inr ⟨fun he => hc he.2.1,fun he => (neg_neg_of_pos ad).not_ge he.2.1,
        ⟨hde.le,hea.le,ad.le⟩⟩)

theorem Cycle.integral_fan (h : Cycle P a b c d e) (hp : IsPentagon P) (f : C(E,ℝ)) :
    (∫ x in P, f x) = det a b c * tri f a b c + det a c d * tri f a c d +
      det a d e * tri f a d e := by
  have hs {p q r : E} (hp' : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) : cell p q r ⊆ P := by
    rintro _ ⟨u,hu,rfl⟩
    exact pt_mem hp.2.1 hp' hq hr hu
  have hi (p q r : E) : Integrable ((cell p q r).indicator f) (volume.restrict P) :=
    (show Integrable f (volume.restrict P) from
      (map_continuous f).continuousOn.integrableOn_compact hp.1).indicator (cell_compact p q r).measurableSet
  have hj : Integrable (fun x => (cell a b c).indicator f x + (cell a c d).indicator f x)
      (volume.restrict P) := (hi a b c).add (hi a c d)
  have hcell {p q r : E} (hmem : cell p q r ⊆ P) (ho : 0 < det p q r) :
      (∫ x in P, (cell p q r).indicator f x) = det p q r * tri f p q r := by
    rw [integral_indicator (cell_compact p q r).measurableSet,
      Measure.restrict_restrict_of_subset hmem, integral_cell, abs_of_pos ho]
  have a₀ := h.mem
  have b₀ := h.next.mem
  have c₀ := h.next.next.mem
  have d₀ := h.next.next.next.mem
  have e₀ := h.next.next.next.next.mem
  rw [← hcell (hs a₀ b₀ c₀) h.abc, ← hcell (hs a₀ c₀ d₀) h.acd, ← hcell (hs a₀ d₀ e₀) h.ade,
    ← integral_add (hi a b c) (hi a c d), ← integral_add hj (hi a d e)]
  apply integral_congr_ae
  filter_upwards [h.fan_ae hp] with x hx
  rcases hx with ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩ <;> simp [u,v,w]

end PentMix.Table
