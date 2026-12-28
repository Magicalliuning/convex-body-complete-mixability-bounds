import CoreTools
import FanTiles

noncomputable section
open Set MeasureTheory FinanceSym3 OddCritical Pointwise
namespace PlanarReserve

variable {C S : Set E} {a r t : ℝ} {n : ℕ} {f : Obs}

def slack (a : ℝ) : ℝ := 1 - a/2
def density (r : ℝ) : ℝ := (r^2)⁻¹
def cost (a : ℝ) : ℝ := (3026/25:ℝ) * density (slack a)

theorem slack_pos (ha : a < 2) : 0 < slack a := by unfold slack; linarith
theorem cost_pos (ha : a < 2) : 0 < cost a := by
  have h := slack_pos ha
  unfold cost density
  positivity

theorem symmetric_origin (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C) :
    (0:E) ∈ interior C := by
  obtain ⟨x,hx⟩ := hC.2.2
  have he : Neg.neg ⁻¹' C = C := Set.ext fun y => (hs y).symm
  have hx' : -x ∈ interior C := by
    rw [← he]
    exact preimage_interior_subset_interior_preimage continuous_neg (by simpa)
  simpa using hC.2.1.interior.midpoint_mem hx hx'

theorem core_zero (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C) : 0 ∈ C :=
  interior_subset (symmetric_origin hC hs)

theorem scaled_symm (hs : ∀ x, x ∈ C ↔ -x ∈ C) (a : ℝ) :
    ∀ x, x ∈ a • C ↔ -x ∈ a • C := by
  have h : ∀ x ∈ a • C, -x ∈ a • C := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨-v,(hs v).mp hv,smul_neg _ _⟩
  exact fun x => ⟨h x,fun hx => by simpa using h _ hx⟩

theorem core_sub (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (ha : 1 ≤ a) : C ⊆ a • C := by
  have hp : 0 < a := lt_of_lt_of_le zero_lt_one ha
  intro x hx
  rw [mem_smul_set_iff_inv_smul_mem₀ hp.ne']
  exact hC.2.1.smul_mem_of_zero_mem (core_zero hC hs) hx
    ⟨by positivity,inv_le_one_of_one_le₀ ha⟩

theorem signed_mem (hv : Convex ℝ S) (hz : (0:E) ∈ S) (hs : ∀ x, x ∈ S ↔ -x ∈ S)
    {x : E} (hx : x ∈ S) (ht : t ∈ Icc (-1:ℝ) 1) : t • x ∈ S := by
  rcases le_total 0 t with h|h
  · exact hv.smul_mem_of_zero_mem hz hx ⟨h,ht.2⟩
  simpa only [neg_smul,smul_neg,neg_neg] using
    hv.smul_mem_of_zero_mem hz ((hs _).mp hx) (t := -t)
      ⟨neg_nonneg.mpr h,by linarith only [ht.1]⟩

theorem add_inside (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    {x : E} (hx : x ∈ t • C) (ht : 0 < t) (hr : 0 ≤ r) (h : t+r ≤ 1) :
    ∀ u ∈ C, x + r • u ∈ C := by
  rintro u hu
  obtain ⟨v,hv,rfl⟩ := hx
  have hpos : 0 < 1-r := by linarith
  have hv' := hC.2.1.smul_mem_of_zero_mem (core_zero hC hs) hv
    (t := t/(1-r)) ⟨by positivity,(div_le_iff₀ hpos).mpr (by linarith)⟩
  have he := hC.2.1 hv' hu hpos.le hr (by ring)
  rw [smul_smul,mul_div_cancel₀ _ hpos.ne'] at he
  exact he

theorem core_nonneg (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C)
    (hsub : C ⊆ S) (hn : 2 ≤ n) (hf : BalancedTest n S f) :
    0 ≤ ∫ x, f x ∂uniformOn C := by
  have h := uniform_repeat hC hs hn f 0 (fun u hu hz => hf u (fun i => hsub (hu i)) hz)
  exact nonneg_of_mul_nonneg_right h (by exact_mod_cast (show 0 < n by omega))

theorem test_three (hf : BalancedTest 3 S f) {x y z : E} (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) (he : x+y+z=0) : 0 ≤ f x + f y + f z := by
  let v : Fin 3 → E := ![x,y,z]
  have hv (i : Fin 3) : v i ∈ S := by
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  have ht := hf v hv (by rw [Fin.sum_univ_three]; exact he)
  rw [Fin.sum_univ_three] at ht
  exact ht

theorem Fan.bound {K : Set E} {ι : Type} [Fintype ι] (F : Fan ι (a • C) K)
    (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C) (ha : 1 ≤ a) :
    F.body ⊆ (3*a/8) • C := by
  let m := (Fintype.card ι : ℝ)
  have hn : Nonempty ι := ⟨F.has_active.some.val⟩
  have hm : 0 < m := by unfold m; exact_mod_cast Fintype.card_pos
  have hm' : m ≤ 3 := by unfold m; exact_mod_cast F.small
  have hv := hC.2.1.smul a
  have hz := core_sub hC hs ha (core_zero hC hs)
  rintro _ ⟨u,hu,rfl⟩
  have hp (i : ι) : u i • F.v i ∈ a • C :=
    signed_mem hv hz (scaled_symm hs a) (F.inside i) (Fan.cube_mem.mp hu i)
  have hmean := hv.sum_mem (t := Finset.univ) (w := fun _ : ι => m⁻¹)
    (z := fun i => u i • F.v i) (fun _ _ => inv_nonneg.mpr hm.le)
    (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; exact mul_inv_cancel₀ hm.ne')
    (fun i _ => hp i)
  have hsmall := hv.smul_mem_of_zero_mem hz hmean (t := m/3)
    ⟨by positivity,by linarith⟩
  rw [← Finset.smul_sum,smul_smul,show m/3*m⁻¹ = 1/3 by field_simp] at hsmall
  obtain ⟨x,hx,he⟩ := hsmall
  change a • x = _ at he
  refine ⟨x,hx,?_⟩
  change (3*a/8) • x = (1/8:ℝ) • ∑ i, u i • F.v i
  calc
    _ = (3/8:ℝ) • a • x := by module
    _ = _ := by rw [he]; module

theorem Fan.shift_inside {K : Set E} {ι : Type} [Fintype ι] (F : Fan ι (a • C) K)
    (hC : IsConvexBody C) (hs : ∀ x, x ∈ C ↔ -x ∈ C) (ha : 1 ≤ a) (ha' : a < 2) :
    ∀ y ∈ F.body, ∀ u ∈ C, y + (5*slack a/4) • u ∈ C := by
  have hp := slack_pos ha'
  exact fun _ hy => add_inside hC hs (F.bound hC hs ha hy) (by linarith)
    (by positivity) (by unfold slack; linarith)

end PlanarReserve
