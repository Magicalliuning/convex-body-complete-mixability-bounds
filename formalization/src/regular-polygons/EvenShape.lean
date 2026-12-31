import Parity
import SymmetricBody

/-! The local symmetric-body inequality is used only on centrally symmetric
polygons. No assertion about other odd polygons is taken from that result. -/
noncomputable section
open Set MeasureTheory
namespace RegularMix.Rest

lemma even_three {k : ℕ} (hk : 3 ≤ k) (he : k%2 = 0) (θ : ℝ) :
    Joint (polygon k 0 1 θ) 3 0 := by
  let K := polygon k 0 1 θ
  have hi : (interior K).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1, zero_lt_one, ?_⟩)⟩
    intro x hx i
    rw [Metric.mem_ball, dist_zero_right] at hx
    simp only [PiLp.zero_apply, sub_zero]
    exact (proj_le_norm _ x).trans hx.le
  have hb : FinanceSym3.IsConvexBody K := ⟨compact_unit hk θ, convex_unit k θ, hi⟩
  apply Many.joint_of_test (compact_unit hk θ) (area_unit hk θ)
  intro f hf
  apply FinanceProof.body_test hb (even_mem hk he θ) f
  intro a ha b hbb c hc heq
  have hm (i : Fin 3) : ![a,b,c] i ∈ K := by
    fin_cases i
    · exact ha
    · exact hbb
    · exact hc
  have hh := hf ![a,b,c] hm (by rw [Fin.sum_univ_three]; exact heq)
  rw [Fin.sum_univ_three] at hh
  exact hh

lemma even_all {k n : ℕ} (hk : 3 ≤ k) (he : k%2 = 0) (hn : 3 ≤ n) (θ : ℝ) :
    Joint (polygon k 0 1 θ) n 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hu : n ≤ 4
    · rcases (show n = 3 ∨ n = 4 by omega) with rfl | rfl
      · exact even_three hk he θ
      · exact (even_two hk he θ).add_zero (even_two hk he θ)
    · have hprev := ih (n-2) (by omega) (by omega)
      simpa only [Nat.sub_add_cancel (by omega : 2 ≤ n)] using
        hprev.add_zero (even_two hk he θ)

end RegularMix.Rest
end
