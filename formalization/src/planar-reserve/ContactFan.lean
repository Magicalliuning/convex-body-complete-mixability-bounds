import Contacts

/- Extra directions carry zero weight. They make the planar box image
   full-dimensional even for a point contact or a collinear pair. -/
noncomputable section
open Set Filter Topology
namespace PlanarReserve

structure Fan (ι : Type) [Fintype ι] (S K : Set E) where
  v : ι → E
  w : ι → ℝ
  small : Fintype.card ι ≤ 3
  inside : ∀ i, v i ∈ S
  active : ∀ i, 0 < w i → v i ∈ K
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  zero : ∑ i, w i • v i = 0
  full : ∀ x : E, ∃ u : ι → ℝ, ∑ i, u i • v i = x
  pin : ∀ u : ι → ℝ, (∑ i, u i • v i) = 0 → ∀ i, 0 < w i → u i = 0 → u = 0

variable {S K : Set E} {ι : Type} [Fintype ι]

theorem pin_kernel (v : ι → E) (ha : AffineIndependent ℝ v)
    (w : ι → ℝ) (hw : ∑ i, w i = 1) (hz : ∑ i, w i • v i = 0)
    (u : ι → ℝ) (hu : ∑ i, u i • v i = 0) (i : ι) (hi : 0 < w i)
    (hu' : u i = 0) : u = 0 := by
  let c := ∑ j, u j
  let d (j : ι) := u j - c * w j
  have hd : ∑ j, d j = 0 := by
    unfold d
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hw,mul_one]
    exact sub_self _
  have hd' : ∑ j, d j • v j = 0 := by
    simp only [d,sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,hu,hz,
      smul_zero,sub_zero]
  have he (j : ι) : u j = c * w j :=
    sub_eq_zero.mp (ha.eq_zero_of_sum_eq_zero hd hd' j (Finset.mem_univ _))
  have hc : c = 0 := (mul_eq_zero.mp ((he i).symm.trans hu')).resolve_right hi.ne'
  funext j
  rw [he,hc,zero_mul]
  rfl

theorem padded_weights {F : Set E} [Fintype F] (s : Finset E)
    (hs : (s : Set E) ⊆ F) (hk : (s : Set E) ⊆ K) (hz : (0:E) ∈ convexHull ℝ (s : Set E)) :
    ∃ w : F → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∑ i, w i • (i:E)) = 0 ∧
      ∀ i, 0 < w i → (i:E) ∈ K := by
  classical
  obtain ⟨b,hb,hb',hc⟩ := Finset.mem_convexHull.mp hz
  rw [Finset.centerMass_eq_of_sum_1 _ _ hb'] at hc
  let w (x : E) := if x ∈ s then b x else 0
  have total {A : Type} [AddCommMonoid A] (g : E → A) (hg : ∀ x ∉ s, g x = 0) :
      (∑ i : F, g i) = ∑ x ∈ s, g x := by
    let t := F.toFinset
    have he : ∀ x, x ∈ t ↔ x ∈ F := fun x => Set.mem_toFinset
    have hst : s ⊆ t := fun x hx => (he x).mpr (hs hx)
    rw [← Finset.sum_subtype t he g]
    exact (Finset.sum_subset hst fun x _ hx => hg x hx).symm
  refine ⟨fun i => w i,?_,?_,?_,?_⟩
  · intro i
    by_cases h : (i:E) ∈ s
    · simpa only [w,if_pos h] using hb i h
    · simp [w,h]
  · rw [total w (by intro x hx; simp [w,hx])]
    exact (Finset.sum_congr rfl fun x hx => if_pos hx).trans hb'
  · rw [total (fun x => w x • x) (by intro x hx; simp [w,hx])]
    exact (Finset.sum_congr rfl fun x hx => by simp [w,hx]).trans hc
  · intro i hi
    by_contra h
    have hn : (i:E) ∉ s := fun hx => h (hk hx)
    simp [w,hn] at hi

theorem fan_exists (h₀ : (0:E) ∈ interior S) (hK : K ⊆ S)
    (hz : (0:E) ∈ convexHull ℝ K) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (Fan ι S K) := by
  classical
  rw [convexHull_eq_union] at hz
  simp only [mem_iUnion,exists_prop] at hz
  obtain ⟨s,hs,ha,hz⟩ := hz
  obtain ⟨F,hF,hi,hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top ha
  let _ := finite_of_fin_dim_affineIndependent ℝ hi
  let _ := Fintype.ofFinite F
  obtain ⟨w,hw,ht,he,hk⟩ := padded_weights s hF hs hz
  have exists_scale (i : F) : ∃ r : ℝ, 0 < r ∧ r • (i:E) ∈ S ∧ (0 < w i → r = 1) := by
    by_cases hh : 0 < w i
    · exact ⟨1,zero_lt_one,by rw [one_smul]; exact hK (hk i hh),fun _ => rfl⟩
    have hc : Continuous (fun r : ℝ => r • (i:E)) := by fun_prop
    have hn := (hc.tendsto 0).eventually
      (show ∀ᶠ x in 𝓝 ((0:ℝ) • (i:E)), x ∈ S by
        rw [zero_smul]; exact mem_interior_iff_mem_nhds.mp h₀)
    have hr : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
    obtain ⟨r,hr,hs⟩ := (hr.and (hn.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨r,hr,hs,fun h => (hh h).elim⟩
  choose c hpos hmem hone using exists_scale
  let v (i : F) := c i • (i:E)
  have eq (i : F) (hi : 0 < w i) : v i = i := by unfold v; rw [hone i hi,one_smul]
  refine ⟨F,inferInstance,⟨⟨v,w,plane_card hi,hmem,fun i h => (eq i h).symm ▸ hk i h,
    hw,ht,?_,?_,?_⟩⟩⟩
  · refine (Finset.sum_congr rfl ?_).trans he
    intro i _
    rcases (hw i).eq_or_lt with h | h
    · rw [← h,zero_smul,zero_smul]
    rw [eq i h]
  · intro x
    have h : x ∈ Submodule.span ℝ F := affineSpan_subset_span
      (show x ∈ affineSpan ℝ F by rw [hspan]; trivial)
    obtain ⟨d,hd⟩ := Submodule.mem_span_iff_of_fintype.mp h
    refine ⟨fun i => d i / c i, (Finset.sum_congr rfl ?_).trans hd⟩
    intro i _
    unfold v
    rw [smul_smul,div_mul_cancel₀ _ (hpos i).ne']
  · intro u hu i hiw hui
    have hh : ∑ j, (u j * c j) • (j:E) = 0 := by
      simpa only [v,smul_smul] using hu
    have h := pin_kernel _ hi w ht he (fun j => u j * c j) hh i hiw (by rw [hui,zero_mul])
    funext j
    exact (mul_eq_zero.mp (congrFun h j)).resolve_right (hpos j).ne'

end PlanarReserve
