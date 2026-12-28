import HeightResult
import WeightedTest

/- Allow a different test in every row, and then insert the distinguished
zero. The rotations in the scalar argument touch only the volume rows. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

variable {d k : ℕ}

lemma multiple_heights (hd : 2 ≤ d) (hk : d ≤ k)
    (g : Fin k → ℝ → ℝ) (hg : ∀ i, Continuous (g i)) {B : ℝ}
    (h : ∀ s : Vec k, (∀ i, s i ∈ Icc (0:ℝ) 1) → (∑ i, s i) = heightTotal d k →
      B ≤ ∑ i, g i (s i)) :
    B ≤ ∑ i, ∫ s, tilt d k s * g i s ∂beta d := by
  have hkp : 0 < k := by omega
  have : NeZero k := ⟨hkp.ne'⟩
  let f := fun s => ∑ i, g i s
  have hf : Continuous f := continuous_finsetSum _ fun i _ => hg i
  have he (s : Vec k) (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) (ht : ∑ i, s i = heightTotal d k) :
      (k:ℝ)*B ≤ ∑ i, f (s i) := by
    have hi (j : Fin k) : B ≤ ∑ i, g i (s (i+j)) :=
      h (fun i => s (i+j)) (fun _ => hs _) ((Equiv.sum_comp (Equiv.addRight j) s).trans ht)
    have hv (i : Fin k) : ∑ j, g i (s (i+j)) = ∑ j, g i (s j) :=
      Equiv.sum_comp (Equiv.addLeft i) (fun j => g i (s j))
    have hn := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hi j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm] at hn
    unfold f
    rw [Finset.sum_comm]
    simpa only [hv] using hn
  have hi (i) : Integrable (fun s => tilt d k s * g i s) (beta d) :=
    beta_int (show 0 < d by omega) ((tilt_cont d k).mul (hg i))
  have h' := le_of_mul_le_mul_left (height_bound hd hk hf he) (Nat.cast_pos.mpr hkp)
  unfold f at h'
  simp only [Finset.mul_sum, integral_finsetSum _ (fun i _ => hi i)] at h'
  exact h'

def along (s : Vec k) : Vec (k+1) := Fin.cons (α := fun _ => ℝ) 0 s

lemma along_zero (s : Vec k) : along s 0 = 0 := Fin.cons_zero _ _
lemma along_succ (s : Vec k) (i : Fin k) : along s i.succ = s i := Fin.cons_succ _ _ _

lemma along_mem {s : Vec k} (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) (i : Fin (k+1)) :
    along s i ∈ Icc (0:ℝ) 1 := by
  cases i using Fin.cases with
  | zero => rw [along_zero]; exact left_mem_Icc.mpr zero_le_one
  | succ i => rw [along_succ]; exact hs i

lemma along_sum (s : Vec k) : ∑ i, along s i = ∑ i, s i := by
  rw [Fin.sum_univ_succ,along_zero,zero_add]; simp only [along_succ]

lemma widths_sum {s : Vec k} (hs : ∑ i, s i = heightTotal d k) :
    (∑ i, (1 - along s i)) = (d:ℝ)*heightTotal d k := by
  rw [Finset.sum_sub_distrib, along_sum, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_succ]
  unfold heightTotal
  field_simp
  ring

lemma height_frame_test (hd : 2 ≤ d) (hk : d ≤ k)
    (s : Vec k) (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) (ht : ∑ i, s i = heightTotal d k)
    (f : Fin (k+1) → Vec d → ℝ) (hf : ∀ i, Continuous (f i)) {B : ℝ}
    (h : ∀ z : Fin (k+1) → Vec d, (∀ i, z i ∈ Δ d) →
      (∀ j, (∑ i, (1 - along s i)*z i j) = heightTotal d k) → B ≤ ∑ i, f i (z i)) :
    B ≤ ∑ i, ∫ z, f i z ∂simple d := by
  have hh := total_ge hk
  apply weighted_test hd (fun i => 1 - along s i) (zero_lt_one.trans_le hh) _ (widths_sum ht) f hf h
  intro i
  obtain ⟨hl,hu⟩ := along_mem hs i
  exact ⟨sub_nonneg.mpr hu, (sub_le_self _ hl).trans hh⟩

end SimplexCone
