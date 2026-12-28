import PlaneOrbit

/- Measurable pieces of the parameter space, indexed by ordered triples
   of supporting forms. A rotation permutes the pieces exactly. -/
noncomputable section
open MeasureTheory Set Filter
namespace GaugePlane
variable {p : V → ℝ}

def domain (p : V → ℝ) : Set State := body p ×ˢ Ioo (0:ℝ) 2

namespace Polygon

abbrev Index (P : Polygon p) := P.Face × P.Face × P.Face

variable (P : Polygon p)

def perm : P.Index ≃ P.Index where
  toFun i := (i.2.1,i.2.2,i.1)
  invFun i := (i.2.2,i.1,i.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def trans (i : P.Index) : State → State := jump i.1 i.2.1 i.2.2

def cell (i : P.Index) : Set State :=
  {w | ∃ y z, Patch P i.1 i.2.1 i.2.2 w.1 w.2 y z}

theorem trans_cont (i : P.Index) : Continuous (P.trans i) := rotate_cont _
theorem trans_pres (i : P.Index) :
    MeasurePreserving (P.trans i) (volume : Measure State) volume := rotate_vol _

theorem cell_sub (i : P.Index) : P.cell i ⊆ domain p := by
  rintro w ⟨y,z,h⟩
  exact ⟨h.inside.le,h.data.pos,h.data.lt⟩

theorem cell_disjoint : Pairwise (fun i j => Disjoint (P.cell i) (P.cell j)) := by
  intro i j hne
  apply Set.disjoint_left.mpr
  rintro w ⟨y,z,h⟩ ⟨y',z',h'⟩
  obtain ⟨ha,hb,hc⟩ := h.unique h'
  exact hne (Prod.ext ha (Prod.ext hb hc))

theorem cell_step {i : P.Index} {w : State} (hw : w ∈ P.cell i) :
    P.trans i w ∈ P.cell (P.perm i) := by
  obtain ⟨y,z,h⟩ := hw
  have he : P.trans i w = (y,shift i.1.val i.2.1.val w.1) := h.step_eq
  rw [he]
  exact ⟨z,w.1,h.cycle⟩

theorem cell_three {i : P.Index} {w : State} (hw : w ∈ P.cell i) :
    P.trans (P.perm (P.perm i)) (P.trans (P.perm i) (P.trans i w)) = w := by
  obtain ⟨y,z,h⟩ := hw
  exact h.third

theorem cell_preimage (i : P.Index) : P.trans i ⁻¹' (P.cell (P.perm i)) = P.cell i := by
  apply Set.Subset.antisymm _ (fun w hw => P.cell_step (i := i) (w := w) hw)
  intro w h
  change P.trans i w ∈ P.cell (P.perm i) at h
  have hinj : Function.Injective (P.trans i) := rotate_inj (basisFor i.1.val i.2.1.val i.2.2.val)
  have he := P.cell_three (i := P.perm i) (w := P.trans i w) h
  have hm := P.cell_step (i := P.perm i) (w := P.trans i w) h
  have hn := P.cell_step (i := P.perm (P.perm i)) (w := P.trans (P.perm i) (P.trans i w)) hm
  have e : P.perm (P.perm (P.perm i)) = i := rfl
  rw [e] at he hn
  rw [hinj he] at hn
  exact hn

theorem cell_meas (i : P.Index) : MeasurableSet (P.cell i) := by
  let f (w : State) := (P.trans i w).1
  let g (w : State) := -(w.1 + f w)
  have hf : Continuous f := (P.trans_cont i).fst
  have hg : Continuous g := (continuous_fst.add hf).neg
  have he : P.cell i =
      {w : State | 0 < cross w.1 (f w)} ∩
      {w | gap p i.1.val (f w) = w.2} ∩
      {w | gap p i.1.val (g w) = 2-w.2} ∩
      { _w : State | 0 < factor (frameMap i.1.val i.2.1.val i.2.2.val)} ∩
      (Prod.fst ⁻¹' {x | P.Peak i.1 x}) ∩
      (f ⁻¹' {y | P.Peak i.2.1 y}) ∩ (g ⁻¹' {z | P.Peak i.2.2 z}) := by
    ext w
    constructor
    · rintro ⟨y,z,h⟩
      have hy : f w = y := congrArg Prod.fst h.step_eq
      have hz : g w = z := by
        rw [show g w = -(w.1+f w) by rfl,hy]
        exact (eq_neg_of_add_eq_zero_right h.fit.sum).symm
      simp only [mem_inter_iff,mem_preimage,mem_ofPred_eq,hy,hz]
      exact ⟨⟨⟨⟨⟨⟨h.fit.orient,h.fit.left⟩,h.fit.right⟩,h.orient⟩,h.one⟩,h.two⟩,h.three⟩
    · rintro ⟨⟨⟨⟨⟨⟨ho,hl⟩,hr⟩,hd⟩,ha⟩,hb⟩,hc⟩
      exact ⟨f w,g w,⟨add_neg_cancel _,ho,hl,hr⟩,hd,ha,hb,hc⟩
  rw [he]
  have hcr : Continuous (fun w : State => cross w.1 (f w)) := by unfold cross; fun_prop
  have hq := gap_cont P.geom i.1.val
  apply MeasurableSet.inter _ ((P.peak_meas _).preimage hg.measurable)
  apply MeasurableSet.inter _ ((P.peak_meas _).preimage hf.measurable)
  apply MeasurableSet.inter _ ((P.peak_meas _).preimage measurable_fst)
  apply MeasurableSet.inter _ (measurableSet_lt measurable_const measurable_const)
  apply MeasurableSet.inter _ (measurableSet_eq_fun (hq.comp hg).measurable
    (measurable_const.sub measurable_snd))
  exact (measurableSet_lt measurable_const hcr.measurable).inter
    (measurableSet_eq_fun (hq.comp hf).measurable measurable_snd)

end Polygon
end GaugePlane
