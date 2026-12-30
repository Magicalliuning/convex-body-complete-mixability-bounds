import GlobalBound
import RimFinite

/-! A global negative test attains its worst signed integral in the closure
of centered vertex lists. An extremal list can have redundant vertices. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Vary

abbrev Corners := Fin 5 → E

def ordered (p : Corners) := CCW (p 0) (p 1) (p 2) (p 3) (p 4)
def polygon (p : Corners) := hull5 (p 0) (p 1) (p 2) (p 3) (p 4)
def shiftBy (p : Corners) (o : E) : Corners := fun i => p i-o
def adjusted (p : Corners) : Corners := shiftBy p (Rim.mean p)

def piece (F : C(E, ℝ)) (a b c : E) := det a b c * tri F a b c
def score (F : C(E, ℝ)) (p : Corners) :=
  piece F (p 0) (p 1) (p 2) + piece F (p 0) (p 2) (p 3) + piece F (p 0) (p 3) (p 4)

def family := adjusted '' {p | ordered p}

structure Worst (n : ℕ) (F : C(E, ℝ)) (p : Corners) : Prop where
  valid : Global n F
  growth : ∃ M : ℝ, ∀ y, ‖y‖-M ≤ F y
  lip : ∃ L : ℝ, 0 < L ∧ ∀ x y, |F x-F y| ≤ L*dist x y
  limit : p ∈ closure family
  neg : score F p < 0
  least : ∀ q ∈ closure family, score F p ≤ score F q

variable {P : Set E} {p q : Corners} {F : C(E, ℝ)} {n : ℕ}

lemma cont_tri {X : Type} [TopologicalSpace X] [LocallyCompactSpace X] [FirstCountableTopology X]
    (F : C(E,ℝ)) {a b c : X → E} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun q => tri F (a q) (b q) (c q)) := by
  apply continuous_parametric_integral_of_continuous
    (f:=fun q x => F (pt (a q) (b q) (c q) x)) _ compact_S
  apply F.continuous.comp
  unfold pt
  fun_prop

lemma cont_score (F : C(E,ℝ)) : Continuous (score F) := by
  have ht (i j k : Fin 5) : Continuous (fun p : Corners => piece F (p i) (p j) (p k)) := by
    apply Continuous.mul
    · unfold det
      fun_prop
    · exact cont_tri F (continuous_apply i) (continuous_apply j) (continuous_apply k)
  exact ((ht 0 1 2).add (ht 0 2 3)).add (ht 0 3 4)

lemma piece_shift (F : C(E,ℝ)) (a b c o : E) :
    piece F (a-o) (b-o) (c-o) = piece (recenter F o) a b c := by
  have hd : det (a-o) (b-o) (c-o) = det a b c := by
    simp only [det,PiLp.sub_apply]
    ring
  have he (x) : pt (a-o) (b-o) (c-o) x = pt a b c x - o := by
    ext i
    simp only [pt,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
    ring
  simp only [piece,hd,tri,he]
  rfl

lemma score_eq (hp : IsPentagon P) (hc : Rim.ordered P p) :
    score F (adjusted p) = ∫ x in P, F (x-centroid P) := by
  simp only [score,adjusted,shiftBy,piece_shift,Rim.mean_eq hp hc]
  exact (hc.integral_fan hp (recenter F (centroid P))).symm

lemma valid_body (h : ordered p) : IsPentagon (polygon p) ∧ Rim.ordered (polygon p) p :=
  ⟨CCW.isPentagon h,CCW.cycle h⟩

lemma list_of (hp : IsPentagon P) : ∃ p : Corners, ordered p ∧ Rim.ordered P p := by
  obtain ⟨a,b,c,d,e,h⟩ := exists_cycle hp
  exact ⟨![a,b,c,d,e],⟨h.abc,h.abd,h.abe,h.acd,h.ace,h.ade,h.bcd,h.bce,h.bde,h.cde⟩,h⟩

lemma bounded_negative {M : ℝ} (hg : ∀ y, ‖y‖-M ≤ F y)
    (hp : p ∈ family) (h : score F p < 0) : ∀ i, p i ∈ Metric.closedBall (0:E) (9*M) := by
  obtain ⟨p,hp,rfl⟩ := hp
  obtain ⟨hP,hc⟩ := valid_body hp
  rw [score_eq hP hc] at h
  intro i
  obtain ⟨_,_,_,hh⟩ := Rim.side hc i
  rw [Metric.mem_closedBall,dist_zero_right,adjusted,shiftBy,Rim.mean_eq hP hc]
  exact (radius hP hg ((sign_iff hP).mpr h) hh.mem).le

theorem extremum (hp : IsPentagon P) (h : Witness P n F) :
    ∃ q, Worst n F q := by
  obtain ⟨M,hM⟩ := h.growth
  let K : Set Corners := {q | ∀ i, q i ∈ Metric.closedBall (0:E) (9*M)}
  have hk : IsCompact K := isCompact_pi_infinite (fun _ : Fin 5 => isCompact_closedBall _ _)
  obtain ⟨p,ho,hp'⟩ := list_of hp
  have hn : score F (adjusted p) < 0 := by
    rw [score_eq hp hp']
    exact (sign_iff hp).mp h.negative
  have hf : adjusted p ∈ family := ⟨p,ho,rfl⟩
  have hs : adjusted p ∈ K ∩ closure family := ⟨bounded_negative hM hf hn,subset_closure hf⟩
  obtain ⟨q,hq,hmin⟩ := (hk.inter_right isClosed_closure).exists_isMinOn
    ⟨_,hs⟩ (cont_score F).continuousOn
  have hn' : score F q < 0 := (hmin hs).trans_lt hn
  refine ⟨q,h.valid,h.growth,h.lip,hq.2,hn',?_⟩
  have hle : family ⊆ {r | score F q ≤ score F r} := by
    intro r hr
    rcases le_or_gt 0 (score F r) with hh|hh
    · exact hn'.le.trans hh
    exact hmin (show r ∈ K ∩ closure family from
      ⟨bounded_negative hM hr hh,subset_closure hr⟩)
  exact fun _ hr => closure_minimal hle (isClosed_le continuous_const (cont_score F)) hr

theorem Worst.approx (h : Worst n F q) {V : Set Corners} (hv : IsOpen V) (hq : q ∈ V) :
    ∃ p, ordered p ∧ adjusted p ∈ V ∧ score F (adjusted p) < 0 := by
  let S := V ∩ {p | score F p < 0}
  have ho : IsOpen S := hv.inter (isOpen_lt (cont_score F) continuous_const)
  obtain ⟨r,hr,p,hp,rfl⟩ := mem_closure_iff.mp h.limit S ho ⟨hq,h.neg⟩
  exact ⟨p,hp,hr.1,hr.2⟩

theorem Worst.returns [NeZero n] (h : Worst n F q) {V : Set Corners} (hv : IsOpen V) (hq : q ∈ V) :
    ∃ p, ordered p ∧ adjusted p ∈ V ∧ IsPentagon (polygon p) ∧ ¬ Published (polygon p) n := by
  obtain ⟨p,hp,hv',hn⟩ := h.approx hv hq
  obtain ⟨hP,hc⟩ := valid_body hp
  rw [score_eq hP hc] at hn
  exact ⟨p,hp,hv',hP,fun he => ((sign_iff hP).mpr hn).not_ge (h.valid.nonneg hP he)⟩

theorem worst_iff :
    ¬ AllPentagons ↔ ∃ n : ℕ, 3 ≤ n ∧ n ≤ 5 ∧ ∃ F q, Worst n F q := by
  constructor
  · intro hf
    unfold AllPentagons at hf
    push Not at hf
    obtain ⟨P,n,hb,he,hn,hw⟩ := hf
    have hp : IsPentagon P := ⟨hb.1,hb.2.1,hb.2.2,he⟩
    obtain ⟨k,hk,hk',hbad⟩ := (bad_count P hp).mp ⟨n,hn,hw⟩
    let _ : NeZero k := ⟨by omega⟩
    obtain ⟨F,hF⟩ := (global_iff hp).mp (fun h => hbad ((published_iff hp k).mp h))
    exact ⟨k,hk,hk',F,extremum hp hF⟩
  rintro ⟨n,hn,_,F,q,h⟩ hall
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨p,_,_,hp,hf⟩ := h.returns isOpen_univ (mem_univ _)
  exact hf (hall _ n ⟨hp.1,hp.2.1,hp.2.2.1⟩ hp.2.2.2 hn)

end PentMix.Table.Vary
