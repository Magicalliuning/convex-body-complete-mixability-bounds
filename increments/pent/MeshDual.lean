import MeshWeights
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Mesh

variable {ι : Type} [Fintype ι] [Nonempty ι] {n : ℕ}

def Accept (D : ι → E) (r : ℝ) (n : ℕ) (s : E) (h : ι → ℝ) :=
  ∀ j : Fin n → ι, dist (∑ i, D (j i)) s ≤ 2*n*r → 0 ≤ ∑ i, h (j i)

theorem envelope {D : ι → E} {r : ℝ} {s : E} {h : ι → ℝ} (hr : 0 < r)
    (ht : Accept D r n s h) :
    ∃ f : C(E,ℝ), (∀ j x, dist x (D j) ≤ r → f x ≤ h j) ∧
      ∀ x : Fin n → E, ∑ i, x i = s → 0 ≤ ∑ i, f (x i) := by
  classical
  let M := ∑ j, |h j|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let L := n*M/r
  have hL : 0 ≤ L := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hM) hr.le
  let c (j : ι) (x : E) := h j + L * max 0 (dist x (D j)-r)
  let f (x : E) := Finset.univ.inf' Finset.univ_nonempty (fun j => c j x)
  have hc (j : ι) : Continuous (c j) := by unfold c; fun_prop
  have hf : Continuous f := by
    have H := Continuous.finset_inf' (f:=c) Finset.univ_nonempty (fun j _ => hc j)
    rw [show f = Finset.univ.inf' Finset.univ_nonempty c from by funext x; simp [f, Finset.inf'_apply]]; exact H
  refine ⟨⟨f,hf⟩,?_,?_⟩
  · intro j x hx
    change f x ≤ h j
    apply (Finset.inf'_le (fun j => c j x) (Finset.mem_univ j)).trans
    unfold c
    rw [max_eq_left (sub_nonpos.mpr hx),mul_zero,add_zero]
  intro x hx
  have he (i : Fin n) : ∃ j, f (x i) = c j (x i) := by
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => c j (x i))
    exact ⟨j,hj⟩
  choose j hj using he
  let W (i : Fin n) := max 0 (dist (x i) (D (j i))-r)
  have hw (i : Fin n) : 0 ≤ W i := le_max_left _ _
  have hm : 0 ≤ ∑ i, W i := Finset.sum_nonneg fun i _ => hw i
  change 0 ≤ ∑ i, f (x i)
  simp_rw [hj]
  change 0 ≤ ∑ i, (h (j i) + L * W i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  by_cases hd : ∀ i, dist (x i) (D (j i)) ≤ 2*r
  · apply add_nonneg (ht j _) (mul_nonneg hL hm)
    rw [← hx,dist_comm]
    apply (dist_sum_sum_le _ x (fun i => D (j i))).trans
    apply (Finset.sum_le_sum (fun i _ => hd i)).trans
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)
  push Not at hd
  obtain ⟨i,hi⟩ := hd
  have hs : r ≤ ∑ t, W t := by
    refine le_trans ?_ (Finset.single_le_sum (fun t _ => hw t) (Finset.mem_univ i))
    exact le_trans (by linarith only [hi]) (le_max_right _ _)
  have hh (t : Fin n) : -M ≤ h (j t) := by
    have hb : |h (j t)| ≤ M := Finset.single_le_sum (f:=fun i => |h i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (j t))
    exact (abs_le.mp hb).1
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun t _ => hh t)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  have he' : L*r=n*M := div_mul_cancel₀ _ hr.ne'
  linarith only [hu,he',mul_le_mul_of_nonneg_left hs hL]

end PentMix.Table.Mesh
