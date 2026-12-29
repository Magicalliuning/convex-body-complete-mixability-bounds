import MeshGap
/- The shape denominator also fixes the spatial resolution. An individual
rejection has a finite linear certificate. If there is any counterexample,
rejections have positive lower grid density for one fixed copy count. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace PentMix.Table.Mesh
open Skip
variable {z : Par} {n m N : ℕ}

theorem depth_card (m : ℕ) : Fintype.card (depth m) = 4^m := by
  induction m with
  | zero => exact Fintype.card_unit
  | succ m ih =>
    change Fintype.card (Fin 4 × depth m) = _
    rw [Fintype.card_prod,Fintype.card_fin,ih,pow_succ']

theorem size_bound (hN : 0 < N) : Fintype.card (Label (Nat.log 4 N)) ≤ 3*N := by
  unfold Label
  rw [Fintype.card_prod,Fintype.card_fin,depth_card]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 4 hN.ne')

def closeEnough (x y : E) (r : ℝ) :=
  (x 0-y 0)^2 + (x 1-y 1)^2 ≤ r^2

lemma arithmetic_dist (x y : E) {r : ℝ} (hr : 0 ≤ r) :
    dist x y ≤ r ↔ closeEnough x y r := by
  rw [dist_eq_norm,EuclideanSpace.norm_eq,Real.sqrt_le_iff,and_iff_right hr,Fin.sum_univ_two]
  simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
  rfl

def Certificate (z : Par) (n m : ℕ) (h : Label m → ℝ) :=
  total z h ≤ -1 ∧
  ∀ j : Fin n → Label m,
    closeEnough (∑ i, rep z m (j i)) (n • mean z) (2*n*rad m) → 0 ≤ ∑ i, h (j i)

lemma fails_iff (z : Par) (n m : ℕ) :
    ¬ passes z n m ↔ ∃ h : Label m → ℝ, Certificate z n m h := by
  have hr := rad_pos m
  have ht := arithmetic_dist (r:=2*(n:ℝ)*rad m)
  constructor
  · intro H
    unfold passes at H
    push Not at H
    obtain ⟨h,hh,hn⟩ := H
    let t := -(total z h)⁻¹
    have hp : 0 ≤ t := (neg_pos.mpr (inv_lt_zero.mpr hn)).le
    refine ⟨fun j => t*h j,?_,?_⟩
    · have he : total z (fun j => t*h j) = t*total z h := by
        unfold total
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
      rw [he,show t=-(total z h)⁻¹ from rfl,neg_mul,inv_mul_cancel₀ hn.ne]
    intro j hj
    rw [← Finset.mul_sum]
    exact mul_nonneg hp (hh j ((ht _ _ (by positivity)).mpr hj))
  rintro ⟨h,h₁,h₂⟩ H
  have hu := H h (fun j hj => h₂ j ((ht _ _ (by positivity)).mp hj))
  linarith only [h₁,hu]

theorem refutes [NeZero n] (hz : z ∈ strict) {h : Label m → ℝ}
    (hc : Certificate z n m h) : IsPentagon (body z) ∧ ¬ Published (body z) n := by
  have hp := isPentagon (strict_info hz).1
  exact ⟨hp,fun H => (fails_iff _ _ _).mpr ⟨h,hc⟩ (necessary hz ((published_iff hp n).mp H) m)⟩

theorem exact [NeZero n] (hz : z ∈ strict) :
    Published (body z) n ↔ ∀ m : ℕ, passes z n m := by
  have hp := (strict_info hz).1
  rw [published_iff (isPentagon hp)]
  constructor
  · exact necessary hz
  intro H
  by_contra hn
  obtain ⟨f,hf⟩ := common_test (n:=n) (z:=z) ⟨hz,fun hg => hn ((mix_iff hp).mpr hg)⟩
  obtain ⟨_,_,hu,_,m,hh⟩ := uniform_reject hf
  exact hh m le_rfl z hu (H _)

def rejected (n N : ℕ) : Set Par :=
  {z | z ∈ strict ∧ ∃ h : Label (Nat.log 4 N) → ℝ, Certificate z n (Nat.log 4 N) h}

def numRejected (n N : ℕ) := count N (rejected n N)

theorem one_witness : ¬ AllPentagons ↔
    ∃ n N : ℕ, 3 ≤ n ∧ n ≤ 5 ∧ 0 < N ∧ ∃ j : Grid N, site j ∈ rejected n N := by
  constructor
  · intro hn
    obtain ⟨n,h₁,h₂,z,hz⟩ := open_failure.mp hn
    obtain ⟨f,hf⟩ := common_test hz
    obtain ⟨U,ho,hu,hs,M,hM⟩ := uniform_reject hf
    obtain ⟨K,hk,hc⟩ := grid_many ho ⟨z,hu,hz.1⟩
    let N := max K (4^M)
    have hN : K ≤ N := le_max_left _ _
    classical
    have h₀ : 0 < count N U := (pow_pos (Nat.div_pos hN hk) 4).trans_le (hc N hN)
    obtain ⟨j,hj⟩ := Finset.card_pos.mp h₀
    have hv : site j ∈ U := (Finset.mem_filter.mp hj).2
    exact ⟨n,N,h₁,h₂,hk.trans_le hN,j,hs hv,(fails_iff _ _ _).mp
      (hM _ (Nat.le_log_of_pow_le (by decide) (le_max_right K (4^M))) _ hv)⟩
  rintro ⟨n,N,h₁,_,_,j,hz,h,hc⟩ H
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨hp,hn⟩ := refutes hz hc
  exact hn ((published_iff hp _).mpr (all_iff.mp H _ hp _ h₁))

theorem density : ¬ AllPentagons ↔
    ∃ n K : ℕ, 3 ≤ n ∧ n ≤ 5 ∧ 0 < K ∧
      ∀ N : ℕ, K ≤ N → (N/K)^4 ≤ numRejected n N := by
  constructor
  · intro H
    obtain ⟨n,h₁,h₂,z,hz⟩ := open_failure.mp H
    obtain ⟨f,hf⟩ := common_test hz
    obtain ⟨U,ho,hu,hs,M,hM⟩ := uniform_reject hf
    obtain ⟨K,hk,hc⟩ := grid_many ho ⟨z,hu,hz.1⟩
    refine ⟨n,max K (4^M),h₁,h₂,hk.trans_le (le_max_left _ _),?_⟩
    intro N hN
    have hkn := (le_max_left _ _).trans hN
    have hm := Nat.le_log_of_pow_le (show 1<4 by decide) ((le_max_right _ _).trans hN)
    have he : N/(max K (4^M)) ≤ N/K := Nat.div_le_div_left (le_max_left _ _) hk
    refine (Nat.pow_le_pow_left he _).trans ((hc N hkn).trans (count_mono ?_ N))
    intro w hw
    exact ⟨hs hw,(fails_iff _ _ _).mp (hM _ hm _ hw)⟩
  rintro ⟨n,K,hn,hm,hk,h⟩
  apply one_witness.mpr
  have h₀ : 0 < count K (rejected n K) :=
    (pow_pos (Nat.div_pos le_rfl hk) 4).trans_le (h K le_rfl)
  classical
  obtain ⟨j,hj⟩ := Finset.card_pos.mp h₀
  exact ⟨n,K,hn,hm,hk,j,(Finset.mem_filter.mp hj).2⟩

theorem threshold : AllPentagons ↔ ∀ n : ℕ, 3 ≤ n → n ≤ 5 →
    ∀ K : ℕ, 0 < K → ∃ N : ℕ, K ≤ N ∧ numRejected n N < (N/K)^4 := by
  rw [← not_iff_not,density]
  push Not
  constructor
  · rintro ⟨n,K,h₁,h₂,hk,h⟩
    exact ⟨n,h₁,h₂,K,hk,h⟩
  rintro ⟨n,h₁,h₂,K,hk,h⟩
  exact ⟨n,K,h₁,h₂,hk,h⟩

end PentMix.Table.Mesh
