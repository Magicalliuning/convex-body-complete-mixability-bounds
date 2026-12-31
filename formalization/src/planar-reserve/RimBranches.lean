import RimCells

noncomputable section
open MeasureTheory Set
namespace GaugePlane.Rim

variable {p : V → ℝ} {P : Polygon p} {a b c : P.Face} {x y z v q : V} {r : ℝ}

theorem Frame.single (h : Frame P a b x r y z) (k : Frame P a c v r y q)
    (hz : p z = r) (hq : p q = r) (ha : a.val x = a.val v)
    (ho : (0 < cross x y ∧ 0 < cross v y) ∨ (cross x y < 0 ∧ cross v y < 0)) :
    x = v := by
  have h₁ := h.back k.sum ha.symm hq.le
  have h₂ := k.back h.sum ha hz.le
  apply h₂.2
  rcases ho with ho | ho
  · exact le_antisymm (le_of_mul_le_mul_left h₂.1 (pos_of_mul_pos_left k.det ho.2.le))
      (le_of_mul_le_mul_left h₁.1 (pos_of_mul_pos_left h.det ho.1.le))
  have bad {d s t : ℝ} (hd : 0 < d*t) (ht : t < 0) (hle : d*s ≤ d*t) : t ≤ s := by
    by_contra! hh
    have hneg : d < 0 := lt_of_not_ge fun h' =>
      hd.not_ge (mul_nonpos_of_nonneg_of_nonpos h' ht.le)
    exact hle.not_gt (mul_lt_mul_of_neg_left hh hneg)
  exact le_antisymm (bad h.det ho.1 h₁.1) (bad k.det ho.2 h₂.1)

def branch (s : Bool) (i : Tag P) : State →ₗ[ℝ] State := if s then left i else right i

theorem branch_embed (s : Bool) (i : Tag P) : MeasurableEmbedding (branch s i) := by
  cases s
  · exact chart_embed false i.2.val i.1.val
  · exact chart_embed true i.1.val i.2.val

theorem branch_pres (s : Bool) (i : Tag P) :
    MeasurePreserving (branch s i) (volume : Measure State) volume := by
  cases s
  · exact chart_pres false i.2.val i.1.val
  · exact chart_pres true i.1.val i.2.val

def sheet (s : Bool) (i : Tag P) : Set State := branch s i '' cell i
def sheets (P : Polygon p) (s : Bool) : Set State := ⋃ i : Tag P, sheet s i

theorem sheet_meas (s : Bool) (i : Tag P) : MeasurableSet (sheet s i) :=
  (branch_embed s i).measurableSet_image' (cell_meas i)

theorem sheets_meas (P : Polygon p) (s : Bool) : MeasurableSet (sheets P s) :=
  MeasurableSet.iUnion (sheet_meas s)

variable {u w : State} {i j : Tag P}

theorem disjoint_images (P : Polygon p) (s : Bool) :
    Pairwise (fun i j : Tag P => Disjoint (sheet s i) (sheet s j)) := by
  intro i j hne
  apply disjoint_left.mpr
  rintro _ ⟨⟨x,r⟩,hu,rfl⟩ ⟨⟨v,t⟩,hw,e⟩
  obtain ⟨y,z,h⟩ := hu
  obtain ⟨y',z',k⟩ := hw
  cases s
  · change right j (v,t) = right i (x,r) at e
    rw [k.imageR,h.imageR] at e
    have ez : z' = z := congrArg Prod.fst e
    subst z'
    have et : t = r := k.levR.symm.trans h.levR
    subst t
    have eb := P.peak_unique h.second k.second.1
    have ea : j.2.val v = i.2.val x := neg_injective (congrArg Prod.snd e)
    have hf : Frame P i.2 j.1 v r z y' := by rw [← eb]; exact k.frame.rev
    rw [eb] at ea
    have ex : x = v := h.frame.rev.single hf h.levL k.levL ea.symm (.inr ⟨h.neg,k.neg⟩)
    subst v
    exact hne (h.unique k)
  · change left j (v,t) = left i (x,r) at e
    rw [k.imageL,h.imageL] at e
    have ey : y' = y := congrArg Prod.fst e
    subst y'
    have et : t = r := k.levL.symm.trans h.levL
    subst t
    have ea := P.peak_unique h.first k.first.1
    have eb : j.1.val v = i.1.val x := add_left_cancel (congrArg Prod.snd e)
    have hf : Frame P i.1 j.2 v r y z' := by rw [← ea]; exact k.frame
    rw [ea] at eb
    have ex : x = v := h.frame.single hf h.levR k.levR eb.symm (.inl ⟨h.ori,k.ori⟩)
    subst v
    exact hne (h.unique k)

theorem between_images (P : Polygon p) : Disjoint (sheets P true) (sheets P false) := by
  refine disjoint_iUnion_left.mpr fun i => disjoint_iUnion_right.mpr fun j => ?_
  apply disjoint_left.mpr
  rintro _ ⟨⟨x,r⟩,⟨y,z,h⟩,rfl⟩ ⟨⟨v,t⟩,⟨y',z',k⟩,e⟩
  change right j (v,t) = left i (x,r) at e
  rw [k.imageR,h.imageL] at e
  have ez : z'=y := congrArg Prod.fst e
  subst z'
  have et : t = r := k.levR.symm.trans h.levL
  subst t
  have ea := P.peak_unique h.first k.second.1
  have eb : r + i.1.val x = -j.2.val v := congrArg Prod.snd e.symm
  have hf : Frame P i.1 j.1 v r y y' := by rw [← ea]; exact k.frame.rev
  rw [ea] at eb
  exact h.frame.separate h.ori h.above.2 hf k.neg k.above.2 eb

theorem sheets_out (P : Polygon p) (s : Bool) : sheets P s ⊆ layer p \ roof p := by
  have aux (y : V) (r t : ℝ) (hr : r ∈ Ioc (1/2:ℝ) 1) (hy : p y = r)
      (ht : t ∈ Ioo 0 r) : (y,t) ∈ layer p \ roof p :=
    ⟨⟨⟨hy.le.trans hr.2,ht.1,ht.2.le.trans hr.2⟩,fun h => hr.1.not_ge (hy.ge.trans h.1)⟩,
     fun h => lt_asymm ht.2 (hy ▸ h.2)⟩
  refine iUnion_subset fun i => ?_
  rintro _ ⟨w,⟨y,z,h⟩,rfl⟩
  cases s
  · change right i w ∈ _
    rw [h.imageR]
    exact aux z _ _ h.above.1 h.levR ⟨neg_pos.mpr h.frame.bx.2,by linarith only [h.frame.bx.1]⟩
  · change left i w ∈ _
    rw [h.imageL]
    exact aux y _ _ h.above.1 h.levL ⟨by linarith only [h.frame.ax.1],by linarith only [h.frame.ax.2]⟩

end GaugePlane.Rim
