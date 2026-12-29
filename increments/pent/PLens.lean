import Mathlib.MeasureTheory.Measure.Haar.Unique
import PGap

/- Match points under successive point reflections, deleting both ends
after each step. All remainders may be nonconvex. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace PentMix.Pair
variable {P R T : Set E} {n k : ℕ} {A : Finset E} {f : E → ℝ} {M : ℝ} {s t : E}

def reflect (s : E) (x : E) := s-x

def lens (R : Set E) (s : E) := R ∩ reflect s ⁻¹' R

lemma flip (s : E) : MeasurePreserving (reflect s) volume volume :=
  (measurePreserving_add_left volume s).comp (Measure.measurePreserving_neg volume)

lemma reflected (R : Set E) (s : E) : reflect s ⁻¹' lens R s = lens R s := by
  ext x
  simp only [lens,mem_preimage,reflect,mem_inter_iff,sub_sub_cancel,and_comm]

lemma measurable (h : MeasurableSet R) (s : E) : MeasurableSet (lens R s) :=
  h.inter (h.preimage (flip s).measurable)

lemma refl_int (R : Set E) (s : E) (f : E → ℝ) :
    (∫ x in lens R s, f (s-x)) = ∫ x in lens R s, f x := by
  have h := (flip s).setIntegral_preimage_emb (MeasurableEquiv.subLeft s).measurableEmbedding f (lens R s)
  rw [reflected] at h
  exact h

def remaining (R : Set E) (s : E) := R \ lens R s

def residue (R : Set E) : List E → Set E
  | [] => R
  | s :: L => residue (remaining R s) L

lemma finite_part (hp : IsPentagon P) (h : R ⊆ P) : volume R ≠ ⊤ :=
  (measure_mono h |>.trans_lt hp.1.measure_lt_top).ne

lemma Gap.charge (hg : Gap P n A f M) (hR : R ⊆ P) (hm : MeasurableSet R)
    (hs : ∀ x ∈ lens P s, M ≤ f x + f (s-x)) :
    M * volume.real (lens R s) ≤ 2 * ∫ x in lens R s, f x := by
  have hsub : lens R s ⊆ P := inter_subset_left.trans hR
  have hi : IntegrableOn f (lens R s) volume :=
    (hg.cont.continuousOn.integrableOn_compact hg.hp.1).mono_set hsub
  have hj : IntegrableOn (fun x => f (s-x)) (lens R s) volume :=
    ((hg.cont.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      hg.hp.1).mono_set hsub
  have hc : IntegrableOn (fun _ => M) (lens R s) volume := integrableOn_const (finite_part hg.hp hsub)
  have he := setIntegral_mono_on hc (hi.add hj) (measurable hm s)
    (fun x hx => hs x ⟨hR hx.1,hR hx.2⟩)
  change (∫ _ in lens R s, M) ≤ ∫ x in lens R s, f x + f (s-x) at he
  rw [setIntegral_const,smul_eq_mul,integral_add hi hj,refl_int,mul_comm,← two_mul] at he
  exact he

lemma Gap.greedy (hg : Gap P n A f M) (hR : R ⊆ P) (hm : MeasurableSet R) (L : List E)
    (hs : ∀ s ∈ L, ∀ x ∈ lens P s, M ≤ f x + f (s-x)) :
    M * (volume.real R - volume.real (residue R L)) ≤ 2 * ∫ x in R, f x := by
  induction L generalizing R with
  | nil =>
    simp only [residue,sub_self,mul_zero]
    exact mul_nonneg (by norm_num) (integral_nonneg hg.nn)
  | cons s L ih =>
    have hl : lens R s ⊆ R := inter_subset_left
    have ht : remaining R s ⊆ P := sdiff_subset.trans hR
    have hm' : MeasurableSet (remaining R s) := hm.diff (measurable hm s)
    have hi : IntegrableOn f R volume :=
      (hg.cont.continuousOn.integrableOn_compact hg.hp.1).mono_set hR
    have hk := ih ht hm' (fun t h => hs t (List.mem_cons_of_mem _ h))
    have hv := measureReal_sdiff (μ:=volume) hl (measurable hm s) (finite_part hg.hp hR)
    have ha := setIntegral_sdiff (measurable hm s) hi hl
    unfold remaining at hk
    rw [hv,ha] at hk
    rw [residue,remaining]
    linarith only [hk,hg.charge hR hm (hs s List.mem_cons_self)]

def moves (P : Set E) (ps : List (Fin k → E)) := ps.map (sumFor P)

def Thin (P : Set E) (k : ℕ) (A : Finset E) :=
  ∃ B : ℝ, ((k+2:ℕ):ℝ)*B < 2*volume.real P ∧
    ∀ ps : List (Fin k → E), (∀ p ∈ ps, ∀ i, p i ∈ A) →
      volume.real P - volume.real (residue P (moves P ps)) ≤ B

theorem Gap.thin (hg : Gap P (k+2) A f M) : Thin P k A := by
  refine ⟨2 * (∫ x in P, f x) / M,?_,?_⟩
  · rw [← mul_div_assoc,div_lt_iff₀ hg.pos]
    linarith only [hg.small]
  intro ps hps
  rw [le_div_iff₀ hg.pos,mul_comm]
  apply hg.greedy (Subset.rfl) hg.hp.1.measurableSet
  intro s hs x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  exact hg.pair (p:=p) (fun i => ⟨hg.pts.inside (hps p hp i),(hg.vanish _ (hps p hp i)).self_of_nhds⟩)
    x hx.1 hx.2

end PentMix.Pair
