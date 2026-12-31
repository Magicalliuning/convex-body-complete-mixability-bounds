import JoinHeight
import ConeMarginal

/- For each missing vertex and fixed height tuple, the weighted frame
balances every remaining column at once. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace SimplexCone

open OMA.S_finance_convex_body_complete_mixability
open ConeRows
variable {d : ℕ} (b : AffineBasis (Fin (d+1)) ℝ (E d))

variable {k : ℕ}

def rowMean (j : Fin (d+1)) (f : Test d) (s : ℝ) :=
  ∫ z, f (row b j s z) ∂simple d

lemma row_fixed (j : Fin (d+1)) (s : ℝ) : Continuous (row b j s) :=
  (row_cont b j).comp (continuous_const.prodMk continuous_id)

lemma rowMean_cont (hd : 2 ≤ d) (j : Fin (d+1)) (f : Test d) :
    Continuous (rowMean b j f) := by
  have := (simple_law hd).prob
  apply continuous_of_dominated (bound := fun _ => ‖f‖)
  · intro s
    exact (f.continuous.comp (row_fixed b j s)).aestronglyMeasurable
  · exact fun s => Eventually.of_forall fun z => f.norm_coe_le_norm _
  · exact integrable_const _
  · exact Eventually.of_forall fun z => f.continuous.comp
      ((row_cont b j).comp (continuous_id.prodMk continuous_const))

lemma balanced_cols (j : Fin (d+1)) {s : Vec k} (ht : ∑ i, s i = heightTotal d k)
    (z : Fin (k+1) → Vec d)
    (hz : ∀ l, (∑ i, (1 - along s i)*z i l) = heightTotal d k) (a : Fin (d+1)) :
    (∑ i, insert j (along s i) (z i) a) = heightTotal d k := by
  rcases j.eq_self_or_eq_succAbove a with rfl|⟨l,rfl⟩
  · simp only [insert_same, along_sum, ht]
  simp only [insert_rest, hz]

lemma balanced_rows (hb : ∑ j, b j = 0) (j : Fin (d+1)) {s : Vec k}
    (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) (ht : ∑ i, s i = heightTotal d k)
    (z : Fin (k+1) → Vec d) (hz : ∀ i, z i ∈ Δ d)
    (hw : ∀ l, (∑ i, (1 - along s i)*z i l) = heightTotal d k) :
    (fun i => row b j (along s i) (z i)) ∈ fixedSum (k+1) (body b) 0 := by
  refine ⟨fun i => point_mem b (insert_mem j (along_mem hs i) (hz i)), ?_⟩
  unfold row point
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, balanced_cols j ht z hw, ← Finset.smul_sum, hb, smul_zero]

lemma test_height_tuple (hd : 2 ≤ d) (hk : d ≤ k) (hb : ∑ j, b j = 0)
    (j : Fin (d+1)) (f : Fin (k+1) → Test d) {B : ℝ}
    (h : ∀ x ∈ fixedSum (k+1) (body b) 0, B ≤ ∑ i, f i (x i))
    (s : Vec k) (hs : ∀ i, s i ∈ Icc (0:ℝ) 1) (ht : ∑ i, s i = heightTotal d k) :
    B ≤ rowMean b j (f 0) 0 + ∑ i : Fin k, rowMean b j (f i.succ) (s i) := by
  let F := fun (i : Fin (k+1)) z => f i (row b j (along s i) z)
  have hc (i) : Continuous (F i) := (f i).continuous.comp (row_fixed b j _)
  have hv : B ≤ ∑ i, ∫ z, F i z ∂simple d :=
    height_frame_test hd hk s hs ht F hc fun z hz hw =>
      h _ (balanced_rows b hb j hs ht z hz hw)
  rw [Fin.sum_univ_succ] at hv
  simpa only [F, along_zero, along_succ, rowMean] using hv

def tiltedMean (k : ℕ) (j : Fin (d+1)) (f : Test d) :=
  ∫ s, tilt d k s * rowMean b j f s ∂beta d

lemma test_vertex (hd : 2 ≤ d) (hk : d ≤ k) (hb : ∑ j, b j = 0)
    (j : Fin (d+1)) (f : Fin (k+1) → Test d) {B : ℝ}
    (h : ∀ x ∈ fixedSum (k+1) (body b) 0, B ≤ ∑ i, f i (x i)) :
    B ≤ rowMean b j (f 0) 0 + ∑ i : Fin k, tiltedMean b k j (f i.succ) := by
  rw [← sub_le_iff_le_add']
  apply multiple_heights hd hk (fun i => rowMean b j (f i.succ))
    (fun _ => rowMean_cont b hd j _)
  intro s hs ht
  exact sub_le_iff_le_add'.mpr (test_height_tuple b hd hk hb j f h s hs ht)

end SimplexCone
