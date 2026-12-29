import TwinRows
import BiEval

/- Balanced complementary pairs of edges for two columns of length
four. The nonnegative weights account for the unsigned triangle laws,
while their signed coefficients add the oriented boundaries. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Skew
open Twin
variable {P : Set E} {o z : E} {X : Fin 3 → E} {Y : Fin 4 → E}
  {f : C(E,ℝ)} {b s u v : Costs}

def total (X : Fin 3 → E) (o : E) (Y : Fin 4 → E) (b s : Costs) (F : E → E → ℝ) :=
  ∑ i, ∑ j, (b i j * circulation F (X (nj j)) (X (nk j)) (Y i) +
    s i j * circulation F o (X j) (Y i))

structure Matches (X : Fin 3 → E) (o : E) (Y : Fin 4 → E) (b s u v : Costs) : Prop where
  base : ∀ i j, det (X (nj j)) (X (nk j)) (Y i) * b i j = u i j
  spoke : ∀ i j, det o (X j) (Y i) * s i j = v i j
  paid : ∃ t, WeightOK u v t

theorem Matches.nonnegative (h : Matches X o Y b s u v) (hp : Frame P z X o)
    (hy : Y ∈ Dual.slice 4 P z) (hf : Twin.Admits P z f) : 0 ≤ total X o Y b s (edgeInt P f) := by
  obtain ⟨t,ht⟩ := h.paid
  have hk := allocate (hp.can_allocate hf hy) ht
  refine hk.trans_eq ?_
  unfold payoff total
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  change u i j * tau f (X (nj j)) (X (nk j)) (Y i) + v i j * tau f (X j) o (Y i) = _
  rw [← h.base,← h.spoke,Twin.tau_flip f o (X j),
    ← tau_area hp.pent f (hp.vert (nj j)) (hp.vert (nk j)) (hy.1 i),
    ← tau_area hp.pent f hp.tip (hp.vert j) (hy.1 i)]
  ring

lemma mkFrame (hp : IsPentagon P) {a b c : E} (ho : o ∈ P)
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (he : a+b+c+o=z) : Frame P z ![a,b,c] o := by
  refine ⟨hp,?_,ho,he⟩
  intro i
  fin_cases i
  · exact ha
  · exact hb
  exact hc

lemma as_column (h : Frame P z X o) :
    ![o,X 0,X 1,X 2] ∈ Dual.slice 4 P z :=
  mk_slice h.tip (h.vert 0) (h.vert 1) (h.vert 2) (by rw [← h.sum];abel)

theorem balanced_law {a b c d e x y : E} (hk : Cycle P a b c d e)
    (hl : Frame P z ![b,d,x] a) (hr : Frame P z ![c,e,y] a)
    {b₁ s₁ u₁ v₁ b₂ s₂ u₂ v₂ : Costs}
    (m₁ : Matches ![b,d,x] a ![a,c,e,y] b₁ s₁ u₁ v₁)
    (m₂ : Matches ![c,e,y] a ![a,b,d,x] b₂ s₂ u₂ v₂)
    {w : ℝ} (hw : 0 < w)
    (he : ∀ F, PathLaw F →
      total ![b,d,x] a ![a,c,e,y] b₁ s₁ F + total ![c,e,y] a ![a,b,d,x] b₂ s₂ F =
      w * boundary F a b c d e) : Published P 4 := by
  have hp := hl.pent
  have hj : Joint P 4 z := by
    apply Dual.joint_of_test hp
    intro f hf
    have h := add_nonneg (m₁.nonnegative hl (as_column hr) hf)
      (m₂.nonnegative hr (as_column hl) hf)
    rw [he _ (edgeInt_law hp.1 f),hk.boundary_identity hp] at h
    rw [uniformOn,integral_smul_measure,smul_eq_mul]
    exact mul_nonneg ENNReal.toReal_nonneg
      (nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h hw) (by norm_num))
  apply (published_iff hp _).mpr
  rw [Mix,← hj.sum_eq_centroid hp]
  exact hj

end PentMix.Table.Param.Skew
