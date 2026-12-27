import SimplexOrbit

/-!
A sharp lower bound using continuous affine coordinates and full support.
The lower bound applies to any nonnegative partition of unity by affine
functions which each attain 1. No mean formula for a simplex is needed.
-/

namespace OMA.S_finance_convex_body_complete_mixability

open MeasureTheory Set

private abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem uniformOn_continuous_bound {d : ℕ} {K : Set (V d)} (hK : IsConvexBody K)
    {f : V d → ℝ} (hf : Continuous f) {c : ℝ} (h : ∀ᵐ x ∂uniformOn K, f x ≤ c) :
    ∀ x ∈ K, f x ≤ c := by
  have hc : K ⊆ closure (interior K) := by
    rw [hK.2.1.closure_interior_eq_closure_of_nonempty_interior hK.2.2]
    exact subset_closure
  have hs : (volume K)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hK.1.measure_lt_top.ne
  have h' : ∀ᵐ x ∂volume.restrict K, f x ≤ c := by
    rw [ae_iff] at h ⊢
    rw [uniformOn, Measure.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hs
  have he : (fun x => min (f x) c) =ᵐ[volume.restrict K] f :=
    h'.mono fun _ ht => min_eq_left ht
  have heq := Measure.eqOn_of_ae_eq he (hf.min continuous_const).continuousOn hf.continuousOn hc
  intro x hx
  have h' : min (f x) c = f x := heq hx
  exact le_of_eq_of_le h'.symm (min_le_right _ _)

private theorem affine_sum_constant {d n : ℕ} (a : V d →ᵃ[ℝ] ℝ) (x : Fin n → V d)
    {s : V d} (hs : ∑ i, x i = s) :
    (∑ i, a (x i)) = a.linear s + (n : ℝ)*a 0 := by
  have he (i : Fin n) : a (x i) = a.linear (x i) + a 0 := by
    simpa only [vadd_eq_add,add_zero] using a.map_vadd (0 : V d) (x i)
  simp only [he, Finset.sum_add_distrib, ← map_sum, hs, Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem lower_bound_by_affine_partition {d n m : ℕ} {K : Set (V d)}
    (hK : IsConvexBody K) (hn : 0 < n) (a : Fin m → V d →ᵃ[ℝ] ℝ)
    (hp : ∀ x ∈ K, ∀ j, 0 ≤ a j x)
    (hu : ∀ x ∈ K, ∑ j, a j x = 1)
    (hv : ∀ j, ∃ x ∈ K, a j x = 1)
    (hm : CompletelyMixable n (uniformOn K)) : m ≤ n := by
  obtain ⟨μ,hμ,hmap,s,hs⟩ := hm
  let C (j : Fin m) := (a j).linear s + (n : ℝ)*a j 0
  let i₀ : Fin n := ⟨0,hn⟩
  have hmem : ∀ᵐ x ∂μ, ∀ i, x i ∈ K := by
    apply ae_all_iff.mpr
    intro i
    have hm : ∀ᵐ z ∂(μ.map (fun y => y i)), z ∈ K := by
      rw [hmap]
      exact uniformOn_ae hK.1
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hm
  have hC (j : Fin m) : 1 ≤ C j := by
    have hc := (a j).continuous_of_finiteDimensional
    have hb : ∀ᵐ z ∂uniformOn K, a j z ≤ C j := by
      rw [← hmap i₀]
      apply (ae_map_iff (μ := μ) (f := fun x : Fin n → V d => x i₀)
        (p := fun z => a j z ≤ C j) (measurable_pi_apply i₀).aemeasurable
        (isClosed_le hc continuous_const).measurableSet).mpr
      filter_upwards [hmem,hs] with x hx hx'
      have ht : (∑ i, a j (x i)) = C j := affine_sum_constant _ _ hx'
      rw [← ht]
      exact Finset.single_le_sum (f := fun i => a j (x i))
        (fun i _ => hp _ (hx i) j) (Finset.mem_univ i₀)
    obtain ⟨z,hz,hz'⟩ := hv j
    exact le_of_eq_of_le hz'.symm (uniformOn_continuous_bound hK hc hb z hz)
  obtain ⟨x,hx,hx'⟩ := (hmem.and hs).exists
  have hsum : (∑ j, C j) = (n : ℝ) := by
    have he (j : Fin m) : C j = ∑ i, a j (x i) := (affine_sum_constant _ _ hx').symm
    simp only [he]
    rw [Finset.sum_comm]
    simp only [fun i => hu _ (hx i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hC j)
  rw [hsum] at ht
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul,
    mul_one, Nat.cast_le] using ht

theorem simplex_lower_bound {d n : ℕ} (hn : 0 < n)
    (b : AffineBasis (Fin (d+1)) ℝ (V d))
    (hm : CompletelyMixable n (uniformOn (convexHull ℝ (range b)))) :
    d + 1 ≤ n := by
  apply lower_bound_by_affine_partition (simplex_body b) hn b.coord _ _ _ hm
  · rw [b.convexHull_eq_nonneg_coord]
    exact fun _ hx => hx
  · exact fun x _ => b.sum_coord_apply_eq_one x
  · intro j
    exact ⟨b j,subset_convexHull ℝ _ (mem_range_self j),by simp [b.coord_apply]⟩

theorem simplex_sharp {d : ℕ} (p : Fin (d+1) → EuclideanSpace ℝ (Fin d))
    (hp : AffineIndependent ℝ p) :
    IsLeast {n : ℕ | 0 < n ∧ CompletelyMixable n (uniformOn (convexHull ℝ (range p)))} (d+1) := by
  let b : AffineBasis (Fin (d+1)) ℝ (V d) :=
    ⟨p,hp,hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_fin,finrank_euclideanSpace_fin])⟩
  exact ⟨⟨Nat.succ_pos _,simplex_critical b⟩,fun _ h => simplex_lower_bound h.1 b h.2⟩

#print axioms lower_bound_by_affine_partition
#print axioms simplex_sharp

end OMA.S_finance_convex_body_complete_mixability
