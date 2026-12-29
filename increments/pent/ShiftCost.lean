import SpreadBudget

/- The zero-set argument only needs the cost inequalities. It does not
require a preselected contact simplex. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Chord
open Normalize Slide Pair
variable {P : Set E} {F : E → ℝ} {M : ℝ} {a b c x y z : E} {A : Finset E}

structure Separator (P : Set E) (F : E → ℝ) (M : ℝ) : Prop where
  hp : IsPentagon P
  cont : Continuous F
  nn : ∀ p, 0 ≤ F p
  pos : 0 < M
  small : 5 * (∫ p in P, F p) < M * volume.real P
  test : ∀ p ∈ Dual.slice 5 P (5 • centroid P), M ≤ ∑ i, F (p i)

lemma separate (hg : Gap P 5 A F M) : Separator P F M :=
  ⟨hg.hp,hg.cont,hg.nn,hg.pos,by simpa using hg.small,hg.test⟩

lemma Separator.cost (h : Separator P F M) (ha : free P F a)
    (hb : free P F b) (hc : free P F c) (hx : x ∈ P) (hy : y ∈ P)
    (he : x+y=triple P a b c) : M ≤ F x + F y := by
  have hv : ![a,b,c,x,y] ∈ Dual.slice 5 P (5 • centroid P) := by
    constructor
    · intro i
      fin_cases i
      · exact ha.1
      · exact hb.1
      · exact hc.1
      · exact hx
      exact hy
    simp [Fin.sum_univ_succ,he,triple]
    abel
  have hm := h.test _ hv
  simpa [Fin.sum_univ_succ,ha.2,hb.2,hc.2] using hm

lemma Separator.small_lens (h : Separator P F M) (ha : free P F a)
    (hb : free P F b) (hc : free P F c) :
    5 * volume.real (lens P (triple P a b c)) < 2 * volume.real P := by
  let s := triple P a b c
  have hsub : lens P s ⊆ P := inter_subset_left
  have hi : IntegrableOn F (lens P s) volume :=
    (h.cont.continuousOn.integrableOn_compact h.hp.1).mono_set hsub
  have hj : IntegrableOn (fun p => F (s-p)) (lens P s) volume :=
    ((h.cont.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      h.hp.1).mono_set hsub
  have hk : IntegrableOn (fun _ => M) (lens P s) volume :=
    integrableOn_const (finite_part h.hp hsub)
  have he := setIntegral_mono_on hk (hi.add hj) (Pair.measurable h.hp.1.measurableSet s)
    (fun p hp => h.cost ha hb hc hp.1 hp.2 (by change p+(s-p)=s;abel))
  change (∫ _ in lens P s, M) ≤ ∫ p in lens P s, F p + F (s-p) at he
  rw [setIntegral_const,smul_eq_mul,integral_add hi hj,refl_int] at he
  have hl : (∫ p in lens P s, F p) ≤ ∫ p in P, F p :=
    setIntegral_mono_set (h.cont.continuousOn.integrableOn_compact h.hp.1)
      (Filter.Eventually.of_forall h.nn) (Filter.Eventually.of_forall hsub)
  change 5*volume.real (lens P s) < 2*volume.real P
  apply lt_of_mul_lt_mul_left _ h.pos.le
  linarith only [he,hl,h.small]

lemma Separator.exclude (h : Separator P F M) (ha : free P F a)
    (hb : free P F b) (hc : free P F c) (hx : x ∈ P) :
    triple P a b c ≠ ray P (13/20) x := by
  intro he
  have hk := h.small_lens ha hb hc
  rw [he] at hk
  linarith only [hk,outward h.hp hx (t:=13/20) (by norm_num),
    measureReal_nonneg (μ:=volume) (s:=P)]

def shrink (z x : E) := (197/200 : ℝ) • x + (3/200 : ℝ) • z

lemma shrink_mem (hp : Convex ℝ P) (hz : z ∈ P) (hx : x ∈ P) : shrink z x ∈ P :=
  hp hx hz (by norm_num) (by norm_num) (by norm_num)

lemma shrink_cont (z : E) : Continuous (shrink z) := by unfold shrink;fun_prop

lemma shrink_area (z : E) (P : Set E) :
    volume (shrink z '' P) = ENNReal.ofReal ((197/200:ℝ)^2) * volume P := by
  have h : shrink z = frame ((3/200:ℝ) • z) (xy (197/200) 0) (xy 0 (197/200)) := by
    funext p
    ext j
    fin_cases j <;> simp [shrink,frame,xy,mul_comm,add_comm]
  rw [h,frame_image_volume]
  norm_num [det,xy]

lemma shrink_integral (hf : Continuous F) (z : E) (P : Set E) :
    (∫ x in shrink z '' P, F x) = (197/200:ℝ)^2 * ∫ x in P, (F ∘ shrink z) x := by
  have he : volume.restrict (shrink z '' P) =
      ENNReal.ofReal ((197/200:ℝ)^2) • ((volume.restrict P).map (shrink z)) := by
    ext U hU
    rw [Measure.restrict_apply hU,← image_preimage_inter,shrink_area,Measure.smul_apply,
      smul_eq_mul,Measure.map_apply (shrink_cont z).measurable hU,
      Measure.restrict_apply ((shrink_cont z).measurable hU)]
  rw [he,integral_smul_measure,integral_map (shrink_cont z).measurable.aemeasurable
    hf.aestronglyMeasurable,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  rfl

lemma Separator.shrunken (h : Separator P F M) (hz : z ∈ P) :
    (197/200:ℝ)^2 * ((volume.real P)⁻¹ * ∫ p in P, (F ∘ shrink z) p) < M/5 := by
  have hsub : shrink z '' P ⊆ P := by
    rintro _ ⟨p,hp,rfl⟩
    exact shrink_mem h.hp.2.1 hz hp
  have hle : (∫ p in shrink z '' P, F p) ≤ ∫ p in P, F p :=
    setIntegral_mono_set (h.cont.continuousOn.integrableOn_compact h.hp.1)
      (Filter.Eventually.of_forall h.nn) (Filter.Eventually.of_forall hsub)
  have hv : 0 < volume.real P := ENNReal.toReal_pos (area_pos h.hp).ne' h.hp.1.measure_lt_top.ne
  rw [mul_left_comm,← shrink_integral h.cont,← div_eq_inv_mul,div_lt_iff₀ hv]
  linarith only [hle,h.small]

end PentMix.Table.Chord
