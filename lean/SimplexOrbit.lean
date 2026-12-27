import Quadrature

/-!
The uniform-on-volume version of the balanced affine orbit construction.
Applied to the cyclic relabellings of any full-dimensional simplex.
-/

namespace OMA.S_finance_convex_body_complete_mixability

open MeasureTheory Set

private abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem mix_of_affine_orbits {d n : ℕ} {K : Set (V d)} (hK : IsConvexBody K)
    (e : Fin n → V d ≃ᵃ[ℝ] V d) (he : ∀ i, e i '' K = K)
    (s : V d) (hz : ∀ x, ∑ i, e i x = s) : CompletelyMixable n (uniformOn K) := by
  have hp := uniformOn_probability hK
  let A (i : Fin n) := (e i).linear.toContinuousLinearEquiv
  have hf (i : Fin n) : (fun x => A i x + e i 0) = (e i : V d → V d) := by
    funext x
    change (e i).linear x + e i 0 = e i x
    have t := (e i).map_vadd (0 : V d) x
    simpa only [vadd_eq_add, add_zero] using t.symm
  have hm (i : Fin n) : (uniformOn K).map (e i) = uniformOn K := by
    have t := uniformOn_affine_image hK.1 hp (A i) (e i 0)
    rw [hf,he] at t
    exact t
  let F : V d → Fin n → V d := fun x i => e i x
  have hF : Measurable F := by
    apply measurable_pi_lambda
    intro i
    change Measurable (e i)
    rw [← hf]
    exact ((A i).continuous.add continuous_const).measurable
  refine ⟨(uniformOn K).map F, Measure.isProbabilityMeasure_map hF.aemeasurable, ?_, s, ?_⟩
  · intro i
    rw [Measure.map_map (measurable_pi_apply i) hF]
    exact hm i
  · rw [ae_map_iff hF.aemeasurable (measurableSet_eq_fun (by fun_prop) measurable_const)]
    exact Filter.Eventually.of_forall hz



private noncomputable def permuteVertices {d : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (V d))
    (σ : Equiv.Perm (Fin (d+1))) : V d →ᵃ[ℝ] V d where
  toFun x := ∑ i, b.coord i x • b (σ i)
  linear := ∑ i, (b.coord i).linear.smulRight (b (σ i))
  map_vadd' := by
    intro x v
    have he (i : Fin (d+1)) : b.coord i (v+x) = (b.coord i).linear v + b.coord i x :=
      (b.coord i).map_vadd x v
    simp only [vadd_eq_add, he, LinearMap.sum_apply,
      LinearMap.smulRight_apply, add_smul, Finset.sum_add_distrib]

private theorem coord_split {d : ℕ} (a : V d →ᵃ[ℝ] ℝ) (x : V d) :
    a x = a.linear x + a 0 := by
  simpa only [vadd_eq_add,add_zero] using a.map_vadd (0 : V d) x

private theorem coord_permute {d : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (V d))
    (σ : Equiv.Perm (Fin (d+1))) (j : Fin (d+1)) (x : V d) :
    b.coord (σ j) (permuteVertices b σ x) = b.coord j x := by
  let a := b.coord (σ j)
  have h : a (permuteVertices b σ x) = ∑ i, b.coord i x * a (b (σ i)) := by
    rw [coord_split a]
    change a.linear (∑ i, b.coord i x • b (σ i)) + a 0 = _
    rw [map_sum]
    have he (i : Fin (d+1)) : b.coord i x * a (b (σ i)) =
        b.coord i x * a.linear (b (σ i)) + b.coord i x * a 0 := by
      rw [coord_split a (b (σ i)), mul_add]
    simp only [map_smul, smul_eq_mul, he, Finset.sum_add_distrib, ← Finset.sum_mul,
      b.sum_coord_apply_eq_one, one_mul]
  change a (permuteVertices b σ x) = _
  rw [h]
  simp [a,b.coord_apply]

private theorem permute_inverse {d : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (V d))
    (σ : Equiv.Perm (Fin (d+1))) (x : V d) :
    permuteVertices b σ.symm (permuteVertices b σ x) = x := by
  apply b.ext_elem
  intro i
  have t := coord_permute b σ.symm (σ i) (permuteVertices b σ x)
  simpa only [Equiv.symm_apply_apply, coord_permute] using t

private noncomputable def permuteEquiv {d : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (V d))
    (σ : Equiv.Perm (Fin (d+1))) : V d ≃ᵃ[ℝ] V d :=
  AffineEquiv.ofBijective (φ := permuteVertices b σ)
    ⟨(show Function.LeftInverse (permuteVertices b σ.symm) (permuteVertices b σ) from
      permute_inverse b σ).injective, fun x => ⟨_,permute_inverse b σ.symm x⟩⟩

private theorem permute_hull {d : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (V d))
    (σ : Equiv.Perm (Fin (d+1))) :
    permuteEquiv b σ '' convexHull ℝ (range b) = convexHull ℝ (range b) := by
  rw [b.convexHull_eq_nonneg_coord]
  change permuteVertices b σ '' _ = _
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    intro i
    obtain ⟨j,rfl⟩ := σ.surjective i
    rw [coord_permute]
    exact hy j
  · intro hx
    refine ⟨permuteVertices b σ.symm x, ?_,permute_inverse b σ.symm x⟩
    intro i
    obtain ⟨j,rfl⟩ := σ.symm.surjective i
    rw [coord_permute]
    exact hx j

theorem simplex_body {d : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (V d)) :
    IsConvexBody (convexHull ℝ (range b)) :=
  ⟨(Set.finite_range b).isCompact_convexHull ℝ,convex_convexHull ℝ _,
    ⟨_,b.centroid_mem_interior_convexHull⟩⟩

theorem simplex_critical {d : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (V d)) :
    CompletelyMixable (d+1) (uniformOn (convexHull ℝ (range b))) := by
  refine mix_of_affine_orbits (simplex_body b)
    (fun i => permuteEquiv b (Equiv.addRight i)) (fun i => permute_hull b _) (∑ i, b i) ?_
  intro x
  change (∑ i : Fin (d+1), ∑ j, b.coord j x • b (j+i)) = ∑ i, b i
  rw [Finset.sum_comm]
  have he (j : Fin (d+1)) : (∑ i, b (j+i)) = ∑ i, b i :=
    Equiv.sum_comp (Equiv.addLeft j) b
  simp only [← Finset.smul_sum, he, ← Finset.sum_smul, b.sum_coord_apply_eq_one, one_smul]

#print axioms mix_of_affine_orbits
#print axioms simplex_critical

end OMA.S_finance_convex_body_complete_mixability
