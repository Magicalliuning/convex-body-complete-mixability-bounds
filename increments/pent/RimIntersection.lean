import RimSides

/-! Choose a transverse pair of supporting lines for a reflected boundary pair.
The maximum of a strictly convex quadratic removes coincident-side choices. -/
noncomputable section
open Set Filter Topology
namespace PentMix.Table.Rim

variable {P : Set E} {p : Fin 5 → E} {x y z r q : E}

lemma parallel_trans (hr : r ≠ 0) (hx : cross x r = 0) (hy : cross y r = 0) :
    cross x y = 0 := by
  have h₀ (i : Fin 2) : cross x y * r i = 0 := by
    unfold cross det at hx hy ⊢
    simp only [PiLp.zero_apply,sub_zero] at hx hy ⊢
    revert i
    rw [Fin.forall_fin_two]
    constructor
    · linear_combination (y 0)*hx - (x 0)*hy
    · linear_combination (y 1)*hx - (x 1)*hy
  by_contra he
  apply hr
  ext i
  exact (mul_eq_zero.mp (h₀ i)).resolve_left he

lemma along (hp : IsPentagon P) (h : ordered P p) (hx : x ∈ frontier P)
    (ht : ∀ i, edge p i x = 0 → cross (dir p i) r = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, x+t • r ∈ frontier P := by
  have h₀ : x ∈ P := hp.1.isClosed.frontier_subset hx
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 ≤ edge p i (x+t • r) := by
    rw [Filter.eventually_all]
    intro i
    rcases ((sides_iff hp h).mp h₀ i).eq_or_lt with hi|hi
    · exact Filter.Eventually.of_forall fun t => by rw [edge_move,ht i hi.symm,mul_zero,add_zero,hi]
    · have hcont : Continuous (fun t : ℝ => edge p i (x+t • r)) :=
        (edge_cont p i).comp (by fun_prop : Continuous (fun t : ℝ => x+t • r))
      have hh : 0 < edge p i (x+(0:ℝ) • r) := by simpa using hi
      exact (continuousAt_const.eventually_lt hcont.continuousAt hh).mono (fun _ e => e.le)
  obtain ⟨i,hi⟩ := tight hp h hx
  filter_upwards [he] with t hmem
  exact on_frontier hp h ((sides_iff hp h).mpr hmem) i
    (by rw [edge_move,ht i hi,hi,mul_zero,add_zero])

def energy (x : E) := (x 0)^2 + (x 1)^2

lemma improve {t : ℝ} (hr : r ≠ 0) (ht : 0 < t) (x : E) :
    energy x < energy (x+t • r) ∨ energy x < energy (x+(-t) • r) := by
  have hv : 0 < (r 0)^2 + (r 1)^2 := by
    by_cases he : r 0 = 0
    · have hn : r 1 ≠ 0 := by
        intro h₁
        apply hr
        ext i
        fin_cases i
        · exact he
        · exact h₁
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hn)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero he) (sq_nonneg _)
  by_contra! h
  simp only [energy,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at h
  linarith only [h.1,h.2,mul_pos (sq_pos_of_pos ht) hv]

lemma transverse_pair (hp : IsPentagon P) (h : ordered P p) (hq : q ∈ P) :
    ∃ x ∈ frontier P, ∃ y ∈ frontier P, x+y=q+q ∧
      ∃ i j, edge p i x = 0 ∧ edge p j y = 0 ∧ cross (dir p i) (dir p j) ≠ 0 := by
  let S := frontier P ∩ (fun x => q+q-x) ⁻¹' frontier P
  have hs : IsCompact S := (hp.1.of_isClosed_subset isClosed_frontier hp.1.isClosed.frontier_subset).inter_right
    (isClosed_frontier.preimage (continuous_const.sub continuous_id))
  have hn : S.Nonempty := by
    obtain ⟨x,hx,y,hy,he⟩ := boundary_pair hp.1 hp.2.1 hq
    exact ⟨x,hx,show q+q-x ∈ frontier P by rwa [← he,add_sub_cancel_left]⟩
  obtain ⟨x,hx,hmax⟩ := hs.exists_isMaxOn hn
    (show ContinuousOn energy S from (show Continuous energy by unfold energy; fun_prop).continuousOn)
  let y := q+q-x
  have hy : y ∈ frontier P := hx.2
  refine ⟨x,hx.1,y,hy,by unfold y;abel,?_⟩
  by_contra! nos
  obtain ⟨i₀,hi₀⟩ := tight hp h hx.1
  obtain ⟨j₀,hj₀⟩ := tight hp h hy
  let r := dir p i₀
  have hx' : ∀ᶠ t : ℝ in 𝓝 0, x+t • r ∈ frontier P :=
    along hp h hx.1 (fun i hi => parallel_trans (dir_ne h j₀) (nos i j₀ hi hj₀) (nos i₀ j₀ hi₀ hj₀))
  have hy' : ∀ᶠ t : ℝ in 𝓝 0, y+t • r ∈ frontier P := by
    apply along hp h hy
    intro j hj
    rw [cross_flip,nos i₀ j hi₀ hj,neg_zero]
  have hs' : ∀ᶠ t : ℝ in 𝓝 0, x+t • r ∈ S := by
    have hv : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0:ℝ))
    filter_upwards [hx',hv.eventually hy'] with t h₁ h₂
    refine ⟨h₁,?_⟩
    change q+q-(x+t • r) ∈ frontier P
    rw [show q+q-(x+t • r)=y+(-t) • r by unfold y;rw [neg_smul];abel]
    exact h₂
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hs'
  have ht : 0 < δ/2 := by positivity
  have hm : x+(δ/2) • r ∈ S := hd (by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; linarith)
  have hm' : x+(-(δ/2)) • r ∈ S := hd (by rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos ht]; linarith)
  rcases improve (dir_ne h i₀) ht x with h₁|h₁
  · exact h₁.not_ge (hmax hm)
  · exact h₁.not_ge (hmax hm')

end PentMix.Table.Rim
