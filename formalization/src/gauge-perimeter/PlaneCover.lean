import PlaneCells

/- Bad directions for the second and third row are pulled back by genuine
   volume-preserving charts before discarding them. -/
noncomputable section
open MeasureTheory Set Filter
namespace GaugePlane

variable {p : V → ℝ}

theorem fst_quasi : Measure.QuasiMeasurePreserving Prod.fst
    (volume : Measure State) (volume : Measure V) := by
  rw [Measure.volume_eq_prod V ℝ]
  exact Measure.quasiMeasurePreserving_fst

namespace Polygon
variable (P : Polygon p)

theorem regular_pull (f : State → State)
    (hf : MeasurePreserving f (volume : Measure State) volume) :
    ∀ᵐ w ∂(volume : Measure State), ∃ a, P.Peak a (f w).1 :=
  hf.quasiMeasurePreserving.ae (fst_quasi.ae P.peak_ae)

theorem cover_point {x : V} {t : ℝ} (hx : x ≠ 0) (hx' : ∃ a, P.Peak a x)
    (hi : p x + p (-x) < 2) (ht : t ∈ Ioo (0:ℝ) 2)
    (hy : ∀ i, ∃ b, P.Peak b (P.trans i (x,t)).1)
    (hz : ∀ i, ∃ c, P.Peak c (P.trans (P.perm i) (P.trans i (x,t))).1) :
    (x,t) ∈ ⋃ i, P.cell i := by
  obtain ⟨a,ha⟩ := hx'
  obtain ⟨y,z,h⟩ := P.section_fit ha hx hi ht.1 ht.2
  obtain ⟨b,hb⟩ := P.hit y
  obtain ⟨c,hc⟩ := P.hit z
  have hf := h.frame_pos ⟨ha,hi,ht.1,ht.2⟩ hb hc
  let i : P.Index := (a,b,c)
  have e₁ : P.trans i (x,t) = (y,shift a.val b.val x) := h.jump_eq hf hb hc
  have e₂ : P.trans (P.perm i) (y,shift a.val b.val x) = (z,shift b.val c.val y) :=
    (h.cycle ha.1 hb).jump_eq (by rw [factor_cycle]; exact hf) hc ha.1
  obtain ⟨b',hb'⟩ := hy i
  obtain ⟨c',hc'⟩ := hz i
  rw [e₁] at hb' hc'
  rw [e₂] at hc'
  have hy' : P.Peak b' y := hb'
  have hz' : P.Peak c' z := hc'
  have byEq := P.peak_unique hy' hb
  have czEq := P.peak_unique hz' hc
  refine mem_iUnion.mpr ⟨i,y,z,h,hf,ha,?_,?_⟩
  · exact (show P.Peak b y from byEq.symm ▸ hy')
  · exact (show P.Peak c z from czEq.symm ▸ hz')

theorem cells_ae : domain p =ᵐ[(volume : Measure State)] (⋃ i, P.cell i) := by
  have := area_haar
  have h₀ : ∀ᵐ x ∂(volume : Measure V), x ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq,not_not]
    exact measure_singleton _
  have h₁ : ∀ᵐ w ∂(volume : Measure State), ∀ i, ∃ b, P.Peak b (P.trans i w).1 :=
    ae_all_iff.mpr fun i => P.regular_pull _ (P.trans_pres i)
  have h₂ : ∀ᵐ w ∂(volume : Measure State), ∀ i,
      ∃ c, P.Peak c (P.trans (P.perm i) (P.trans i w)).1 :=
    ae_all_iff.mpr fun i => P.regular_pull _ ((P.trans_pres (P.perm i)).comp (P.trans_pres i))
  filter_upwards [fst_quasi.ae h₀, fst_quasi.ae P.peak_ae, fst_quasi.ae P.geom.strict_ae,
    h₁,h₂] with w hx hx' hi hy hz
  apply propext
  exact ⟨fun hw => P.cover_point hx hx' (hi hw.1) hw.2 hy hz,
    fun hw => iUnion_subset P.cell_sub hw⟩

theorem domain_sum :
    (volume : Measure State).restrict (domain p) =
      Measure.sum (fun i => volume.restrict (P.cell i)) := by
  rw [Measure.restrict_congr_set P.cells_ae]
  exact Measure.restrict_iUnion P.cell_disjoint P.cell_meas

theorem assemble : ∃ T : State → State,
    MeasurePreserving T (volume.restrict (domain p)) (volume.restrict (domain p)) ∧
    ∀ i, EqOn T (P.trans i) (P.cell i) := by
  obtain ⟨a,_⟩ := P.hit 0
  have : Nonempty P.Index := ⟨a,a,a⟩
  have hdis : Pairwise fun i j => EqOn (P.trans i) (P.trans j) (P.cell i ∩ P.cell j) := by
    intro i j hij w hw
    exact False.elim (Set.disjoint_left.mp (P.cell_disjoint hij) hw.1 hw.2)
  obtain ⟨T,hT,h⟩ := exists_measurable_piecewise P.cell P.cell_meas P.trans
    (fun i => (P.trans_cont i).measurable) hdis
  have hm (i : P.Index) : (volume.restrict (P.cell i)).map T =
      volume.restrict (P.cell (P.perm i)) := by
    have he := (P.trans_pres i).restrict_preimage (P.cell_meas (P.perm i))
    rw [P.cell_preimage] at he
    refine (Measure.map_congr ?_).trans he.map_eq
    filter_upwards [ae_restrict_mem (P.cell_meas i)] with w hw
    exact h i hw
  refine ⟨T,⟨hT,?_⟩,h⟩
  rw [P.domain_sum,Measure.map_sum hT.aemeasurable]
  simp_rw [hm]
  exact Measure.sum_comp_equiv P.perm (fun i => volume.restrict (P.cell i))

end Polygon
end GaugePlane
