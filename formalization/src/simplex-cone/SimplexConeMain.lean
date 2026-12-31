import JoinMarginals

/- The only exported target. The explicit origin value is arbitrary. The
vertex centroid is the expectation of normalized volume as checked below. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

open OMA.S_finance_convex_body_complete_mixability
open ConeRows
variable {d n : ℕ}

lemma centroid_formula (p : Fin (d+1) → E d) :
    Finset.univ.centroid ℝ p = ((d+1:ℕ):ℝ)⁻¹ • ∑ j, p j := by
  rw [Finset.centroid_eq_centerMass _ Finset.univ_nonempty, Finset.centerMass,
    Finset.sum_centroidWeights_eq_one_of_nonempty _ _ Finset.univ_nonempty, inv_one, one_smul]
  simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin, Finset.smul_sum]

lemma volume_centroid (hd : 2 ≤ d) (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    (∫ x, x ∂volumeLaw b) = Finset.univ.centroid ℝ b := by
  have h := simple_law (m := d+1) (by omega)
  have hp : 0 < d := by omega
  have he (i : Fin (d+1)) : (∫ x, x i ∂simple (d+1)) = ((d+1:ℕ):ℝ)⁻¹ := by
    have hg := coord_integral hp h i (f := fun t => t) continuous_id'
    rw [hg, beta_mean hp, Nat.cast_add, Nat.cast_one, one_div]
  rw [← volume_eq b h, integral_map (cont_point b).measurable.aemeasurable
    (f := fun x => x) continuous_id'.aestronglyMeasurable, centroid_formula]
  unfold point
  rw [integral_finsetSum _ (fun i _ => (simplex_integrable h (continuous_apply i)).smul_const (b i))]
  simp only [integral_smul_const, he, Finset.smul_sum]

lemma geometric_partners (hd : 2 ≤ d) (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hc : Finset.univ.centroid ℝ b = 0) {k : ℕ} (hk : d ≤ k) (z : E d) :
    let K := body b
    let μ := volumeLaw b
    let ν := μ.map (rayWith K z)
    (∫ x, x ∂μ) = 0 ∧ IsProbabilityMeasure μ ∧ Measurable (rayWith K z) ∧
    (∀ x ≠ 0, rayWith K z x ∈ frontier K ∧ (∃ r : ℝ, 0 < r ∧ rayWith K z x = r • x) ∧
      ∀ t : ℝ, 0 < t → t • x ∈ frontier K → t • x = rayWith K z x) ∧
    IsProbabilityMeasure ν ∧ Polar μ ν ∧ Partners k K μ ν := by
  have hb : ∑ j, b j = 0 :=
    (smul_eq_zero_iff_right (by positivity : ((d+1:ℕ):ℝ)⁻¹ ≠ 0)).mp
      ((centroid_formula b).symm.trans hc)
  have hp : 0 < d := by omega
  refine ⟨(volume_centroid hd b).trans hc, uniformOn_probability (simplex_body b),
    rayWith_meas b hb z, ray_spec b hb z, ?_⟩
  rw [cone_eq b hp z]
  exact ⟨cone_prob b hb, simplex_polar b hp hb (simple_law hd), simplex_partners b hd hk hb⟩

/-- One prescribed cone marginal and all remaining marginals equal to volume,
with the vector sum zero almost surely, for every admissible count. -/
theorem main (d : ℕ) (hd : 2 ≤ d)
    (p : Fin (d+1) → EuclideanSpace ℝ (Fin d)) (hp : AffineIndependent ℝ p)
    (hc : Finset.univ.centroid ℝ p = 0) (n : ℕ) (hn : d+1 ≤ n)
    (z : EuclideanSpace ℝ (Fin d)) :
    let K := convexHull ℝ (Set.range p)
    let μ := uniformOn K
    let ν := μ.map (rayWith K z)
    ∃ π : Measure (Fin n → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧
      π.map (fun x => x ⟨0,lt_of_lt_of_le (Nat.succ_pos d) hn⟩) = ν ∧
      (∀ i : Fin n, i.val ≠ 0 → π.map (fun x => x i) = μ) ∧
      (∀ᵐ x ∂π, ∑ i, x i = 0) := by
  let b : AffineBasis (Fin (d+1)) ℝ (E d) :=
    ⟨p,hp,hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by rw [Fintype.card_fin,finrank_euclideanSpace_fin])⟩
  cases n with
  | zero => omega
  | succ k =>
    have hk : d ≤ k := Nat.le_of_succ_le_succ hn
    obtain ⟨_,_,_,_,_,_,π,hπ,hs,h₀,hi⟩ := geometric_partners hd b hc hk z
    refine ⟨π,hπ,h₀,?_,hs.mono fun _ hx => hx.2⟩
    intro i h
    cases i using Fin.cases with
    | zero => exact (h rfl).elim
    | succ j => exact hi j

end SimplexCone
