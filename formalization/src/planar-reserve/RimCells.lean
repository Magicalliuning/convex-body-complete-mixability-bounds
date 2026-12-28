import RimChart

noncomputable section
open MeasureTheory Set Filter
namespace GaugePlane.Rim

variable {p : V → ℝ} {P : Polygon p}

abbrev Tag (P : Polygon p) := P.Face × P.Face

def left (i : Tag P) := chart true i.1.val i.2.val
def right (i : Tag P) := chart false i.2.val i.1.val

structure Patch (i : Tag P) (w : State) (y z : V) : Prop where
  above : w ∈ roof p
  frame : Frame P i.1 i.2 w.1 w.2 y z
  ori : 0 < cross w.1 y
  first : P.Peak i.1 y
  second : P.Peak i.2 z

def cell (i : Tag P) : Set State := {w | ∃ y z, Patch i w y z}

variable {i j : Tag P} {u w : State} {y z v q : V}

theorem Patch.imageL (h : Patch i w y z) :
    left i w = (y,w.2+i.1.val w.1) := h.frame.image true

theorem Patch.imageR (h : Patch i w y z) :
    right i w = (z,-i.2.val w.1) := h.frame.rev.image false

theorem Patch.levL (h : Patch i w y z) : p y = w.2 := h.first.1.symm.trans h.frame.left
theorem Patch.levR (h : Patch i w y z) : p z = w.2 := h.second.1.symm.trans h.frame.right
theorem Patch.neg (h : Patch i w y z) : cross w.1 z < 0 := by
  rw [cross_swap h.frame.sum]
  exact neg_neg_of_pos h.ori

theorem Patch.unique (h : Patch i w y z) (k : Patch j w v q) : i = j := by
  have hd := h.frame.left_max h.ori k.frame.sum k.levL k.levR
  have hd' := k.frame.left_max k.ori h.frame.sum h.levL h.levR
  have hv := hd.2 (le_antisymm hd.1 hd'.1)
  subst v
  have hq : z = q := add_left_cancel (h.frame.sum.trans k.frame.sum.symm)
  subst q
  exact Prod.ext (P.peak_unique k.first h.first.1) (P.peak_unique k.second h.second.1)

theorem cell_disjoint (P : Polygon p) : Pairwise (fun i j : Tag P => Disjoint (cell i) (cell j)) := by
  intro i j ne
  apply disjoint_left.mpr
  rintro w ⟨_,_,h⟩ ⟨_,_,k⟩
  exact ne (h.unique k)

theorem cell_meas (i : Tag P) : MeasurableSet (cell i) := by
  let f := fun w => (left i w).1
  let g := fun w => (right i w).1
  have hf : Continuous f := (left i).continuous_of_finiteDimensional.fst
  have hg : Continuous g := (right i).continuous_of_finiteDimensional.fst
  have e : cell i = roof p ∩ {w | w.1 + f w + g w = 0} ∩
      {w | i.1.val (f w) = w.2} ∩ {w | i.2.val (g w) = w.2} ∩
      {w | -w.2 < i.1.val w.1} ∩ {w | i.1.val w.1 < 0} ∩
      {w | -w.2 < i.2.val w.1} ∩ {w | i.2.val w.1 < 0} ∩
      {w | 0 < cross w.1 (f w)} ∩ {w | P.Peak i.1 (f w)} ∩ {w | P.Peak i.2 (g w)} := by
    ext w
    constructor
    · rintro ⟨y,z,h⟩
      have he : f w = y := congrArg Prod.fst h.imageL
      have he' : g w = z := congrArg Prod.fst h.imageR
      simp only [mem_inter_iff,mem_ofPred_eq,he,he']
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.above,h.frame.sum⟩,h.frame.left⟩,h.frame.right⟩,
        h.frame.ax.1⟩,h.frame.ax.2⟩,h.frame.bx.1⟩,h.frame.bx.2⟩,h.ori⟩,h.first⟩,h.second⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu,hs⟩,ha⟩,hb⟩,ha₁⟩,ha₂⟩,hb₁⟩,hb₂⟩,hp⟩,h₁⟩,h₂⟩
      exact ⟨f w,g w,hu,⟨hs,ha,hb,⟨ha₁,ha₂⟩,⟨hb₁,hb₂⟩⟩,hp,h₁,h₂⟩
  rw [e]
  have ha := i.1.val.continuous_of_finiteDimensional
  have hb := i.2.val.continuous_of_finiteDimensional
  have hc : Continuous (fun w : State => cross w.1 (f w)) := by unfold cross; fun_prop
  refine MeasurableSet.inter (MeasurableSet.inter (MeasurableSet.inter ?_
      (measurableSet_lt measurable_const hc.measurable))
    ((P.peak_meas i.1).preimage hf.measurable)) ((P.peak_meas i.2).preimage hg.measurable)
  refine MeasurableSet.inter (MeasurableSet.inter ?_
    (measurableSet_lt measurable_snd.neg (hb.measurable.comp measurable_fst)))
    (measurableSet_lt (hb.measurable.comp measurable_fst) measurable_const)
  refine MeasurableSet.inter (MeasurableSet.inter ?_
    (measurableSet_lt measurable_snd.neg (ha.measurable.comp measurable_fst)))
    (measurableSet_lt (ha.measurable.comp measurable_fst) measurable_const)
  exact (((roof_meas P.geom).inter
    (measurableSet_eq_fun ((continuous_fst.add hf).add hg).measurable measurable_const)).inter
    (measurableSet_eq_fun (ha.comp hf).measurable measurable_snd)).inter
    (measurableSet_eq_fun (hb.comp hg).measurable measurable_snd)

theorem fst_quasi : Measure.QuasiMeasurePreserving Prod.fst
    (volume : Measure State) (volume : Measure V) := by
  rw [Measure.volume_eq_prod V ℝ]
  exact Measure.quasiMeasurePreserving_fst

theorem cells_ae (P : Polygon p) (hs : ∀ x, p (-x) = p x) :
    roof p =ᵐ[(volume : Measure State)] ⋃ i : Tag P, cell i := by
  have h₁ : ∀ᵐ w ∂(volume : Measure State), ∀ i : Tag P, ∃ a, P.Peak a (left i w).1 :=
    ae_all_iff.mpr fun i => (chart_pres true i.1.val i.2.val).quasiMeasurePreserving.ae
      (fst_quasi.ae P.peak_ae)
  have h₂ : ∀ᵐ w ∂(volume : Measure State), ∀ i : Tag P, ∃ a, P.Peak a (right i w).1 :=
    ae_all_iff.mpr fun i => (chart_pres false i.2.val i.1.val).quasiMeasurePreserving.ae
      (fst_quasi.ae P.peak_ae)
  filter_upwards [fst_quasi.ae (generic_ae P),h₁,h₂] with w hg h₁ h₂
  apply propext
  change w ∈ roof p ↔ w ∈ ⋃ i : Tag P, cell i
  rw [mem_iUnion]
  constructor
  · intro hu
    obtain ⟨y,z,he,ho,hy,hz⟩ := rim_exists P.geom hs hg.1 hu.2
    obtain ⟨a,ha⟩ := P.hit y
    obtain ⟨b,hb⟩ := P.hit z
    have hf : Frame P a b w.1 w.2 y z :=
      ⟨he,ha.trans hy,hb.trans hz,face_coord hs hg he hu.2 (ha.trans hy) hz,
        face_coord hs hg (by rw [add_right_comm]; exact he) hu.2 (hb.trans hz) hy⟩
    let i : Tag P := (a,b)
    obtain ⟨a',ha'⟩ := h₁ i
    obtain ⟨b',hb'⟩ := h₂ i
    have e₁ : left i w = (y,w.2+a.val w.1) := hf.image true
    have e₂ : right i w = (z,-b.val w.1) := hf.rev.image false
    rw [e₁] at ha'
    rw [e₂] at hb'
    have hpa : P.Peak a' y := ha'
    have hpb : P.Peak b' z := hb'
    have ea := P.peak_unique hpa ha
    have eb := P.peak_unique hpb hb
    exact ⟨i,y,z,hu,hf,ho,(show P.Peak a y from ea.symm ▸ hpa),(show P.Peak b z from eb.symm ▸ hpb)⟩
  · rintro ⟨_,_,_,h⟩
    exact h.above

end GaugePlane.Rim
