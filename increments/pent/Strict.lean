import PentagonLevelEdge

/- Stability of a finite homogeneous system. The zero vector must be
its entire feasible cone at the reference parameter. -/
noncomputable section
open Set Filter Topology
namespace PentMix.Table.Local
variable {X : Type} [TopologicalSpace X] {k : ℕ} {o : X}

structure Stable (o : X) (B : X → (Fin k → ℝ) → Prop) : Prop where
  shrink : ∀ x z (t : ℝ), 0 < t → B x z → B x (t • z)
  escape : ∀ z, ¬ B o z → ∀ᶠ p : X × (Fin k → ℝ) in 𝓝 (o,z), ¬ B p.1 p.2

lemma Stable.and {A B : X → (Fin k → ℝ) → Prop} (ha : Stable o A) (hb : Stable o B) :
    Stable o (fun x z => A x z ∧ B x z) where
  shrink x z t ht h := ⟨ha.shrink x z t ht h.1,hb.shrink x z t ht h.2⟩
  escape z h := by
    by_cases hA : A o z
    · exact (hb.escape z (fun hB => h ⟨hA,hB⟩)).mono fun _ hn r => hn r.2
    exact (ha.escape z hA).mono fun _ hn r => hn r.1

lemma Stable.of_cost (o : X) (f : X → (Fin k → ℝ) → ℝ)
    (h : ∀ x z (t : ℝ), f x (t • z) = t*f x z)
    (hc : ∀ z, ContinuousAt (fun p : X × (Fin k → ℝ) => f p.1 p.2) (o,z)) :
    Stable o (fun x z => 0 ≤ f x z) where
  shrink x z t ht hz := by rw [h]; exact mul_nonneg ht.le hz
  escape z hz := (hc z).eventually (gt_mem_nhds (not_le.mp hz)) |>.mono
    fun _ hn => not_le.mpr hn

theorem Stable.near {B : X → (Fin k → ℝ) → Prop} (h : Stable o B)
    (hz : ∀ z, B o z → z = 0) :
    ∀ᶠ x in 𝓝 o, ∀ z, B x z → z = 0 := by
  have he : ∀ᶠ x in 𝓝 o, ∀ z ∈ Metric.sphere (0 : Fin k → ℝ) 1, ¬ B x z := by
    apply (isCompact_sphere (0 : Fin k → ℝ) 1).eventually_forall_of_forall_eventually
    intro z hmem
    apply h.escape
    intro hB
    rw [hz z hB] at hmem
    simp at hmem
  filter_upwards [he] with x hx
  intro z hB
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  apply hx (‖z‖⁻¹ • z) _ (h.shrink x z _ (inv_pos.mpr hp) hB)
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    inv_mul_cancel₀ hp.ne']

end PentMix.Table.Local
