import Erase

/-! The two-cell fan for the quadrilateral obtained by deleting one vertex. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Vary

structure Four (a b c d : E) : Prop where
  abc : 0 < det a b c
  abd : 0 < det a b d
  acd : 0 < det a c d
  bcd : 0 < det b c d

def region (a b c d : E) := convexHull ℝ ({a,b,c,d} : Set E)

variable {a b c d x : E} {p : Corners}

lemma quad_order (ho : ordered p) : Four (p 0) (p 2) (p 3) (p 4) := by
  unfold ordered at ho
  exact ⟨ho.acd,ho.ace,ho.ade,ho.cde⟩

lemma region_compact (a b c d : E) : IsCompact (region a b c d) :=
  (show ({a,b,c,d} : Set E).Finite by simp).isCompact_convexHull ℝ

lemma region_convex (a b c d : E) : Convex ℝ (region a b c d) := convex_convexHull _ _

lemma region_mem (a b c d : E) :
    a ∈ region a b c d ∧ b ∈ region a b c d ∧ c ∈ region a b c d ∧ d ∈ region a b c d := by
  unfold region
  refine ⟨?_,?_,?_,?_⟩ <;> apply subset_convexHull ℝ <;> simp

lemma Four.body (h : Four a b c d) :
    OMA.S_finance_convex_body_complete_mixability.IsConvexBody (region a b c d) := by
  obtain ⟨ha,hb,hc,hd⟩ := region_mem a b c d
  have hv := region_convex a b c d
  exact ⟨region_compact _ _ _ _,hv,_,diagonal_inside hv ha hb hc hd h.abc h.acd
    (t:=1/2) (by norm_num) (by norm_num)⟩

lemma Four.next (h : Four a b c d) : Four b c d a := by
  refine ⟨h.bcd,?_,?_,?_⟩
  · rw [det_next];exact h.abc
  · rw [det_next];exact h.abd
  · rw [det_next];exact h.acd

lemma rotate_region (a b c d : E) : region b c d a = region a b c d := by
  unfold region
  congr 1
  ext x
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

lemma Four.left (h : Four a b c d) (hx : x ∈ region a b c d) : 0 ≤ det a b x := by
  have hs : ({a,b,c,d} : Set E) ⊆ {u | 0 ≤ det a b u} := by
    intro y hy
    simp only [mem_insert_iff,mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · simp [det]
    · simp [det]
    · exact h.abc.le
    · exact h.abd.le
  have hv : Convex ℝ {u | 0 ≤ det a b u} := by
    intro u hu v hv r s hr ht he
    change 0 ≤ det a b (r • u + s • v)
    rw [det_combo _ _ _ _ _ _ he]
    exact add_nonneg (mul_nonneg hr hu) (mul_nonneg ht hv)
  exact convexHull_min hs hv hx

lemma Four.integral (h : Four a b c d) (F : C(E,ℝ)) :
    (∫ x in region a b c d, F x) = piece F a b c + piece F a c d := by
  let P := region a b c d
  have hk := h.body.1
  have hs {x y z : E} (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) : cell x y z ⊆ P := by
    rintro _ ⟨u,hu,rfl⟩
    exact pt_mem h.body.2.1 hx hy hz hu
  obtain ⟨ha,hb,hc,hd⟩ := region_mem a b c d
  have hi (x y z : E) : Integrable ((cell x y z).indicator F) (volume.restrict P) :=
    (show Integrable F (volume.restrict P) from
      F.continuous.continuousOn.integrableOn_compact hk).indicator (cell_compact x y z).measurableSet
  have ht {x y z : E} (hh : cell x y z ⊆ P) (hpos : 0 < det x y z) :
      (∫ a in P, (cell x y z).indicator F a) = piece F x y z := by
    rw [integral_indicator (cell_compact x y z).measurableSet,
      Measure.restrict_restrict_of_subset hh,integral_cell,abs_of_pos hpos]
    rfl
  rw [← ht (hs ha hb hc) h.abc,← ht (hs ha hc hd) h.acd,← integral_add (hi a b c) (hi a c d)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) hk.measurableSet,
    ae_restrict_of_ae (ae_det_ne h.acd.ne')] with x hx hn
  have hb' := h.next.left (show x ∈ region b c d a by rw [rotate_region];exact hx)
  have hc' := h.next.next.left (show x ∈ region c d a b by rw [rotate_region,rotate_region];exact hx)
  have hd' := h.next.next.next.left (show x ∈ region d a b c by
    rw [rotate_region,rotate_region,rotate_region];exact hx)
  rcases lt_or_gt_of_ne hn with ht|ht
  · have h₁ : x ∈ cell a b c :=
      (cell_pos h.abc).mpr ⟨hb',by rw [det_swap a c];exact (neg_pos.mpr ht).le,h.left hx⟩
    have h₂ : x ∉ cell a c d := fun he => ht.not_ge ((cell_pos h.acd).mp he).2.2
    simp [h₁,h₂]
  · have h₁ : x ∉ cell a b c := by
      intro he
      have hh := ((cell_pos h.abc).mp he).2.1
      rw [det_swap a c] at hh
      exact (neg_neg_of_pos ht).not_ge hh
    have h₂ : x ∈ cell a c d := (cell_pos h.acd).mpr ⟨hc',hd',ht.le⟩
    simp [h₁,h₂]

lemma erased_integral (ho : ordered p) (F : C(E,ℝ)) :
    (∫ x in region (p 0) (p 2) (p 3) (p 4), F x) = score F (erase p) := by
  rw [erase_formula]
  exact (quad_order ho).integral F

lemma Four.independent (h : Four a b c d) : LinearIndependent ℝ ![c-a,d-b] := by
  have he : 0 < det 0 (c-a) (d-b) := by
    have hd : det 0 (c-a) (d-b) = det a b c + det a c d := by
      simp only [det,PiLp.sub_apply,PiLp.zero_apply]
      ring
    rw [hd]
    exact add_pos h.abc h.acd
  apply Fintype.linearIndependent_iff.mpr
  intro g hg k
  rw [Fin.sum_univ_two] at hg
  change g 0 • (c-a) + g 1 • (d-b) = 0 at hg
  have h₀ := congrArg (fun p : E => p 0) hg
  have h₁ := congrArg (fun p : E => p 1) hg
  simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul] at h₀ h₁
  have hx : g 0 * det 0 (c-a) (d-b) = 0 := by
    simp only [det,PiLp.zero_apply,sub_zero]
    linear_combination ((d-b) 1)*h₀ - ((d-b) 0)*h₁
  have hy : g 1 * det 0 (c-a) (d-b) = 0 := by
    simp only [det,PiLp.zero_apply,sub_zero]
    linear_combination ((c-a) 0)*h₁ - ((c-a) 1)*h₀
  fin_cases k
  · exact (mul_eq_zero.mp hx).resolve_right he.ne'
  · exact (mul_eq_zero.mp hy).resolve_right he.ne'

lemma Four.crossing (h : Four a b c d) : (openSegment ℝ a c ∩ openSegment ℝ b d).Nonempty := by
  let T := det a b c + det a c d
  have hT : 0 < T := add_pos h.abc h.acd
  have hT' : det b c d + det a b d = T := by
    unfold T det
    ring
  refine ⟨(det b c d/T) • a + (det a b d/T) • c,
    ⟨_,_,div_pos h.bcd hT,div_pos h.abd hT,by rw [← add_div,hT',div_self hT.ne'],rfl⟩,
    ⟨_,_,div_pos h.acd hT,div_pos h.abc hT,?_,?_⟩⟩
  · rw [← add_div,add_comm,div_self hT.ne']
  ext i
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  have hcoord := det_coords a b c d i
  rw [det_swap a c] at hcoord
  linarith only [hcoord]

end PentMix.Table.Vary
