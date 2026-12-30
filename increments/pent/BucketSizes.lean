import BucketPairs

/-! The lattice does not grow with the number of columns in a sum.
All lookup domains have size linear in the number of triangle labels. -/
noncomputable section
open Set
namespace PentMix.Table.Mesh
open Skip Normalize

variable {z : Par} {m : ℕ} {ι : Type}

lemma node_unit (hz : z ∈ strict) (j : Fin 5) (i : Fin 2) : |node z j i| ≤ 1 := by
  obtain ⟨h1,h2,h3,h4⟩ := strict_unit hz
  have h (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |xy x y i| ≤ 1 := by
    fin_cases i
    · exact hx
    · exact hy
  fin_cases j
  · exact h 0 0 (by norm_num) (by norm_num)
  · exact h z.1 (-z.2.2.1) (by rw [abs_of_pos h1.1];exact h1.2.le)
      (by rw [abs_neg,abs_of_pos h3.1];exact h3.2.le)
  · exact h 1 0 (by norm_num) (by norm_num)
  · exact h 0 1 (by norm_num) (by norm_num)
  · exact h (-z.2.2.2) z.2.1 (by rw [abs_neg,abs_of_pos h4.1];exact h4.2.le)
      (by rw [abs_of_pos h2.1];exact h2.2.le)

lemma body_unit (hz : z ∈ strict) (i : Fin 2) : body z ⊆ {x : E | |x i| ≤ 1} := by
  rw [show body z = convexHull ℝ (range (node z)) by rw [range_node];rfl]
  apply convexHull_min
  · rintro _ ⟨j,rfl⟩
    exact node_unit hz j i
  intro x hx y hy a b ha hb he
  change |x i| ≤ 1 at hx
  change |y i| ≤ 1 at hy
  change |(a • x + b • y) i| ≤ 1
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)).trans (by simpa using he.le)

lemma nearest_bound (m : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |nearest m x| ≤ ((2^m:ℕ):ℤ) := by
  have hd : (0:ℝ) ≤ 2^m := by positivity
  have hi : nearest m x < ((2^m:ℕ):ℤ)+1 := by
    have h : (nearest m x:ℝ) < 2^m+1 := by
      unfold nearest
      linarith only [Int.floor_le ((2:ℝ)^m*x+1/2),mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hd]
    exact_mod_cast h
  have hl : -((2^m:ℕ):ℤ)-1 < nearest m x := by
    have h : -(2:ℝ)^m-1 < (nearest m x:ℝ) := by
      unfold nearest
      linarith only [Int.lt_floor_add_one ((2:ℝ)^m*x+1/2),mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hd]
    exact_mod_cast h
  rw [abs_le]
  omega

def Boxed (A : ι → Bin) (R : ℕ) :=
  ∀ i, |(A i).1| ≤ (R:ℤ) ∧ |(A i).2| ≤ (R:ℤ)

lemma bin_boxed (hz : z ∈ strict) (m : ℕ) : Boxed (bin z m) (2^m) := by
  intro i
  have h : rep z m i ∈ body z := (mesh_info hz i).1.1
  exact ⟨nearest_bound m (body_unit hz 0 h),nearest_bound m (body_unit hz 1 h)⟩

lemma Boxed.next {A : ι → Bin} {R : ℕ} (h : Boxed A R) : Boxed (level A) (2*R) := by
  intro v
  obtain ⟨ij,hij⟩ := v.property
  have he : level A v = A ij.1 + A ij.2 := hij.symm
  rw [he]
  have h₁ := add_le_add (h ij.1).1 (h ij.2).1
  have h₂ := add_le_add (h ij.1).2 (h ij.2).2
  simp only [Prod.fst_add,Prod.snd_add,two_mul]
  exact ⟨(abs_add_le _ _).trans h₁,(abs_add_le _ _).trans h₂⟩

lemma Boxed.count {A : ι → Bin} {R : ℕ} (h : Boxed A R) :
    (sums A).ncard ≤ (4*R+1)^2 := by
  let I := Finset.Icc (-((2*R:ℕ):ℤ)) ((2*R:ℕ):ℤ)
  have hi : I.card = 4*R+1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  have hs : sums A ⊆ ((I ×ˢ I : Finset Bin) : Set Bin) := by
    intro v hv
    have hb := h.next ⟨v,hv⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hb.1),
      Finset.mem_Icc.mpr (abs_le.mp hb.2)⟩
  apply (Set.ncard_le_ncard hs (I ×ˢ I).finite_toSet).trans
  rw [Set.ncard_coe_finset,Finset.card_product,hi,pow_two]

theorem table_sizes (hz : z ∈ strict) (m : ℕ) :
    Fintype.card (Label m) = 3*4^m ∧ (sums (bin z m)).ncard ≤ (4*2^m+1)^2 ∧
       (sums (level (bin z m))).ncard ≤ (8*2^m+1)^2 := by
  have hb := bin_boxed hz m
  refine ⟨?_,hb.count,?_⟩
  · unfold Label; rw [Fintype.card_prod,Fintype.card_fin,depth_card]
  · exact hb.next.count.trans (le_of_eq (by ring))

end PentMix.Table.Mesh
