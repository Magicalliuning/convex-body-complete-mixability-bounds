import ContactHull

/- Supporting an observable from below at its optimal intercept.
   The zero barycentre lies in the convex hull of the contact points. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace PlanarReserve

abbrev Lin := E →L[ℝ] ℝ

variable {S : Set E} {f : Obs} {m : ℝ} {L : Lin}

def Minor (f : Obs) (S : Set E) (m : ℝ) (L : Lin) : Prop :=
  ∀ x ∈ S, m + L x ≤ f x

def Best (f : Obs) (S : Set E) (m : ℝ) (L : Lin) : Prop :=
  Minor f S m L ∧ ∀ t M, Minor f S t M → t ≤ m

theorem minor_bounds {δ : ℝ} (hd : 0 < δ) (hδ : Metric.closedBall (0:E) δ ⊆ S)
    (hm : -‖f‖ ≤ m) (h : Minor f S m L) : ‖L‖ ≤ 4*‖f‖/δ := by
  apply ContinuousLinearMap.opNorm_le_of_shell hd (by positivity)
    (c := (2:ℝ)) (by norm_num)
  intro x hx hx'
  have hh (y : E) (hy : ‖y‖ < δ) : L y ≤ 2*‖f‖ := by
    have hmem : y ∈ S := hδ (by simpa only [Metric.mem_closedBall,dist_zero_right] using hy.le)
    have hf := le_trans (le_abs_self (f y)) (show |f y| ≤ ‖f‖ from f.norm_coe_le_norm y)
    linarith only [h y hmem,hm,hf]
  have hlo := hh (-x) (by rwa [norm_neg])
  rw [map_neg] at hlo
  rw [Real.norm_eq_abs,abs_le]
  norm_num at hx
  have hcost : 2*‖f‖ ≤ 4*‖f‖/δ * ‖x‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left hx (norm_nonneg f)]
  exact ⟨by linarith only [hlo,hcost],(hh x hx').trans hcost⟩

theorem best_exists (h₀ : (0:E) ∈ interior S) (f : Obs) :
    ∃ m L, Best f S m L := by
  obtain ⟨δ,hd,hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp h₀)
  let T := {q : ℝ × Lin | -‖f‖ ≤ q.1 ∧ Minor f S q.1 q.2}
  have he : T = {q : ℝ × Lin | -‖f‖ ≤ q.1} ∩
      ⋂ x ∈ S, {q : ℝ × Lin | q.1 + q.2 x ≤ f x} := by
    ext q
    simp [T,Minor]
  have hc : IsClosed T := by
    rw [he]
    exact (isClosed_le continuous_const continuous_fst).inter
      (isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_le (continuous_fst.add (continuous_snd.clm_apply continuous_const)) continuous_const)
  have ht : IsCompact T := by
    refine ((isCompact_Icc (a := -‖f‖) (b := ‖f‖)).prod (isCompact_closedBall (0:Lin) (4*‖f‖/δ))).of_isClosed_subset hc ?_
    intro q hq
    have hu := hq.2 0 (interior_subset h₀)
    rw [map_zero,add_zero] at hu
    refine ⟨⟨hq.1,hu.trans ((le_abs_self _).trans (f.norm_coe_le_norm 0))⟩,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact minor_bounds hd hδ hq.1 hq.2
  have hn : (-‖f‖,(0:Lin)) ∈ T := by
    refine ⟨le_rfl,fun x _ => ?_⟩
    change -‖f‖ + 0 ≤ f x
    rw [add_zero]
    exact (abs_le.mp (show |f x| ≤ ‖f‖ from f.norm_coe_le_norm x)).1
  obtain ⟨q,hq,hmax⟩ := ht.exists_isMaxOn ⟨_,hn⟩ continuous_fst.continuousOn
  refine ⟨q.1,q.2,hq.2,fun t M h => ?_⟩
  rcases le_total t (-‖f‖) with ht | ht
  · exact ht.trans hq.1
  exact hmax (show (t,M) ∈ T from ⟨ht,h⟩)

def contacts (f : Obs) (S : Set E) (m : ℝ) (L : Lin) :=
  S ∩ {x | m + L x = f x}

theorem contact_hull (hc : IsCompact S) (h : Best f S m L) :
    (0:E) ∈ convexHull ℝ (contacts f S m L) := by
  by_contra hout
  have ht : IsCompact (contacts f S m L) :=
    hc.inter_right (isClosed_eq (continuous_const.add L.continuous) f.continuous)
  obtain ⟨M,b,hb,hm⟩ := geometric_hahn_banach_point_closed (convex_convexHull _ _)
    (compact_hull ht).isClosed hout
  rw [map_zero] at hb
  have hk : IsCompact (S ∩ {x | M x ≤ 0}) :=
    hc.inter_right (isClosed_le M.continuous continuous_const)
  have hg : Continuous (fun x => f x - L x) := f.continuous.sub L.continuous
  obtain ⟨t,ht',hgap⟩ := hk.exists_forall_le' hg.continuousOn (a := m) (by
    intro x hx
    apply lt_of_le_of_ne (le_sub_iff_add_le.mpr (h.1 x hx.1))
    intro he
    have hmem : x ∈ contacts f S m L := ⟨hx.1,eq_sub_iff_add_eq.mp he⟩
    exact (hb.trans (hm x (subset_convexHull ℝ _ hmem))).not_ge hx.2)
  obtain ⟨B,hB⟩ := hc.bddAbove_image M.continuous.norm.continuousOn
  let A := max B 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let u := (t-m)/(2*A)
  have hu : 0 < u := div_pos (sub_pos.mpr ht') (by positivity)
  let N : Lin := L - u • M
  have hs (x : E) (hx : x ∈ S) : m < f x - N x := by
    change m < f x - (L x - u * M x)
    rcases le_or_gt (M x) 0 with hmx | hmx
    · have hlow : -M x ≤ A := (neg_le_abs _).trans
        ((show |M x| ≤ B from hB ⟨x,hx,rfl⟩).trans (le_max_left _ _))
      have he : u * A = (t-m)/2 := by unfold u; field_simp
      have hh := mul_le_mul_of_nonneg_left hlow hu.le
      linarith only [ht',hgap x ⟨hx,hmx⟩,he,hh]
    · linarith only [h.1 x hx,mul_pos hu hmx]
  obtain ⟨t',ht'',h'⟩ := hc.exists_forall_le' (f.continuous.sub N.continuous).continuousOn hs
  exact ht''.not_ge (h.2 t' N fun x hx => le_sub_iff_add_le.mp (h' x hx))

end PlanarReserve
