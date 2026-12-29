import MeshSize
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Mesh
variable {P : Set E} {t : Tile} {m : ℕ}

lemma tile_sum (hp : IsPentagon P) (h : t.inside P) (ht : 0 < t.area) (f : C(E,ℝ)) (m : ℕ) :
    (∑ i : depth m, (tileAt t m i).value f) = 4^m * t.value f := by
  induction m generalizing t with
  | zero =>
    change (∑ _ : Unit, t.value f) = _
    simp
  | succ m ih =>
    change (∑ i : Fin 4 × depth m, (tileAt (t.subs i.1) m i.2).value f) = _
    rw [Fintype.sum_prod_type]
    have he (i : Fin 4) := ih (h.down hp.2.1 i) (by rw [sub_area]; exact div_pos ht (by norm_num))
    simp_rw [he]
    rw [← Finset.mul_sum, sub_sum hp h ht,pow_succ]
    ring

lemma sub_integral (t : Tile) {f : C(E,ℝ)} {a : ℝ}
    (h₁ : ∀ u ∈ S, f (pt t.a t.b t.c u) ≤ a) :
    t.value f ≤ volume.real S * a := by
  have hf : Integrable (fun u => f (pt t.a t.b t.c u)) (volume.restrict S) :=
    ((map_continuous f).comp (cont_pt _ _ _)).continuousOn.integrableOn_compact compact_S
  have hs : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact compact_S.measure_lt_top⟩
  have he := integral_mono_ae hf (integrable_const a)
    ((ae_restrict_mem compact_S.measurableSet).mono h₁)
  simpa only [Tile.value,tri,integral_const,measureReal_restrict_apply_univ,smul_eq_mul] using he

end PentMix.Table.Mesh
