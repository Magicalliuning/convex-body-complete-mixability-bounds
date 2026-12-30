import SkewOutCore

/-! Five compatible three-point columns on the boundary of every out-of-band cut.
Each original vertex occurs. Two columns share the same point on the sloping edge. -/
noncomputable section
open Set
namespace PentMix.Table.Param.SkewThreeRim
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open PentMix.Table.Param.SkewOut Normalize

variable {u v : ℝ}

def ratio (u v : ℝ) := (fx u v - v)/(1-v)
def level (u v : ℝ) := gy u v + (1-u)*ratio u v
def top (u v : ℝ) := xy (fx u v) (1 - (1-u)*ratio u v)

theorem height_identity (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    denUV u v * (1-v) * (u-level u v) = (1-u)*v^2 + u^2*(1-v) := by
  have hD := (denUV_pos hu.1 hu.2 hv.1 hv.2).ne'
  have hv' := (sub_pos.mpr hv.2).ne'
  unfold level ratio fx gy
  field_simp [hD,hv']
  unfold denUV
  ring

theorem order (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (hout : v*(1+u)<u) :
    ratio u v ∈ Ioo (0:ℝ) 1 ∧ 0 < gy u v ∧ gy u v < level u v ∧ level u v < u ∧
    level u v < 1 + gy u v - u ∧ 1 + gy u v - u < 1 := by
  have hD := denUV_pos hu.1 hu.2 hv.1 hv.2
  have e := fx_sub_v hD.ne'
  have h₁ : 0 < fx u v - v := pos_of_mul_pos_right (e.symm ▸ sub_pos.mpr hout) hD.le
  have h₂ : ratio u v ∈ Ioo (0:ℝ) 1 := by
    refine ⟨div_pos h₁ (sub_pos.mpr hv.2),(div_lt_one (sub_pos.mpr hv.2)).mpr ?_⟩
    linarith only [(fx_bounds hu.1 hu.2 hv.1 hv.2).2]
  have hl : level u v < u := by
    have hp : 0 < denUV u v * (1-v) * (u-level u v) := by
      rw [height_identity hu hv]
      exact add_pos (mul_pos (sub_pos.mpr hu.2) (sq_pos_of_pos hv.1))
        (mul_pos (sq_pos_of_pos hu.1) (sub_pos.mpr hv.2))
    exact sub_pos.mp (pos_of_mul_pos_right hp (mul_pos hD (sub_pos.mpr hv.2)).le)
  have hg : gy u v < level u v := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hu.2) h₂.1)
  refine ⟨h₂,(gy_bounds hu.1 hu.2 hv.1 hv.2).1,hg,hl,?_,by linarith⟩
  unfold level
  linarith only [mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr h₂.2)]

theorem top_eq (hv : v < 1) : top u v = blend (C 1 u) (D 1 v) (ratio u v) := by
  have h : ratio u v * (1-v) = fx u v-v := div_mul_cancel₀ _ (sub_pos.mpr hv).ne'
  ext l
  fin_cases l <;> simp [top,blend,C,D,xy,PiLp.add_apply,PiLp.smul_apply]
  · linarith only [h]
  · ring

abbrev column (u v : ℝ) : Set (Fin 3 → E) :=
  Dual.slice 3 (Skew.beveled 1 u v) (3 • centroid (Skew.beveled 1 u v))

theorem five_columns (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (hout : v*(1+u)<u) :
    ![O,top u v,xy 1 (level u v)] ∈ column u v ∧
    ![B 1,xy 0 (level u v),top u v] ∈ column u v ∧
    ![C 1 u,xy (fx u v) 0,xy 0 (1+gy u v-u)] ∈ column u v ∧
    ![D 1 v,xy (fx u v-v) 0,xy 1 (gy u v)] ∈ column u v ∧
    ![E₀ 1,xy (fx u v) 0,xy 1 (gy u v)] ∈ column u v := by
  have hsz := bevel_size hu.1 hu.2 hv.1 hv.2
  have h := hsz.order.cycle
  have hc := hsz.pent.2.1
  obtain ⟨hr,hg,hg',hl,hl',hl''⟩ := order hu hv hout
  have htop : top u v ∈ Skew.beveled 1 u v := by
    rw [top_eq hv.2]
    exact blend_mem hc h.next.next.mem h.next.next.next.mem ⟨hr.1.le,hr.2.le⟩
  have bottom {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : xy p 0 ∈ Skew.beveled 1 u v := by
    have e : blend (B 1) O p = xy p 0 := by
      ext l
      fin_cases l <;> simp [blend,B,O,xy,PiLp.add_apply,PiLp.smul_apply]
    rw [← e]
    exact blend_mem hc h.next.mem h.mem hp
  have left {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) : xy 0 p ∈ Skew.beveled 1 u v := by
    have e : blend (E₀ 1) O p = xy 0 p := by
      ext l
      fin_cases l <;> simp [blend,E₀,O,xy,PiLp.add_apply,PiLp.smul_apply]
    rw [← e]
    exact blend_mem hc h.next.next.next.next.mem h.mem hp
  have right {p : ℝ} (hp : p ∈ Icc (0:ℝ) u) : xy 1 p ∈ Skew.beveled 1 u v := by
    have e : blend (C 1 u) (B 1) (p/u) = xy 1 p := by
      ext l
      fin_cases l <;> simp [blend,C,B,xy,PiLp.add_apply,PiLp.smul_apply,
        div_mul_cancel₀ _ hu.1.ne']
    rw [← e]
    exact blend_mem hc h.next.next.mem h.next.mem
      ⟨div_nonneg hp.1 hu.1.le,(div_le_one hu.1).mpr hp.2⟩
  have hf := fx_bounds hu.1 hu.2 hv.1 hv.2
  have hf' := v_le_fx hu.1 hu.2 hv.1 hv.2 hout.le
  have hf₀ := bottom ⟨hf.1.le,hf.2.le⟩
  have hL := right ⟨hg.le,(hg'.trans hl).le⟩
  refine ⟨mk_slice3 h.mem htop (right ⟨(hg.trans hg').le,hl.le⟩) ?_,
    mk_slice3 h.next.mem (left ⟨(hg.trans hg').le,(hl.trans hu.2).le⟩) htop ?_,
    mk_slice3 h.next.next.mem hf₀ (left ⟨by linarith,hl''.le⟩) ?_,
    mk_slice3 h.next.next.next.mem (bottom ⟨sub_nonneg.mpr hf',by linarith [hv.1,hf.2]⟩) hL ?_,
    mk_slice3 h.next.next.next.next.mem hf₀ hL ?_⟩
  all_goals
    rw [three_centroid_beveled hu.1 hu.2 hv.1 hv.2]
    ext l
    fin_cases l <;> simp [O,B,C,D,E₀,top,level,xy,PiLp.add_apply] <;> ring

end PentMix.Table.Param.SkewThreeRim
