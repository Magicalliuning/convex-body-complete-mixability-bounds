import CenterPrice

/-! Ten endpoint moments vanish at a strict extremal pentagon.
The limit case with redundant points is retained separately. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace PentMix.Table.Vary

variable {p : Corners} {F : C(E,ℝ)} {n : ℕ}

lemma nearby (ho : ordered p) {q : ℝ → Corners} (hc : Continuous q) (he : q 0 = p) :
    ∀ᶠ t in 𝓝 (0:ℝ), ordered (q t) := by
  have hs (i j k : Fin 5) (h : 0 < det (p i) (p j) (p k)) :
      ∀ᶠ t in 𝓝 (0:ℝ), 0 < det (q t i) (q t j) (q t k) := by
    have hd : Continuous (fun t => det (q t i) (q t j) (q t k)) := by
      unfold det
      fun_prop
    exact continuousAt_const.eventually_lt hd.continuousAt (by rwa [he])
  unfold ordered at ho
  filter_upwards [hs 0 1 2 ho.abc,hs 0 1 3 ho.abd,hs 0 1 4 ho.abe,
    hs 0 2 3 ho.acd,hs 0 2 4 ho.ace,hs 0 3 4 ho.ade,hs 1 2 3 ho.bcd,
    hs 1 2 4 ho.bce,hs 1 3 4 ho.bde,hs 2 3 4 ho.cde] with t a b c d e f g h i j
  exact ⟨a,b,c,d,e,f,g,h,i,j⟩

lemma free_of_ordered (ho : ordered p) (v : Corners) : free p v :=
  (nearby ho (move_cont p v) (move_zero p v)).mono (fun _ h => subset_closure h)

def EdgeZero (F : C(E,ℝ)) (x y : E) :=
  tri F x x y = 0 ∧ tri F x y y = 0

def AllEdges (F : C(E,ℝ)) (p : Corners) :=
  EdgeZero F (p 0) (p 1) ∧ EdgeZero F (p 1) (p 2) ∧ EdgeZero F (p 2) (p 3) ∧
  EdgeZero F (p 3) (p 4) ∧ EdgeZero F (p 4) (p 0)

def rotate (p : Corners) : Corners := ![p 1,p 2,p 3,p 4,p 0]

lemma rotate_order (ho : ordered p) : ordered (rotate p) := CCW.next ho

lemma rotate_speed (h : ∀ v, speed F p v = 0) (v : Corners) : speed F (rotate p) v = 0 := by
  have he := h ![v 4,v 0,v 1,v 2,v 3]
  rw [speed_eq] at he ⊢
  change rate F (p 0) (p 1) (v 4) (v 0) + rate F (p 1) (p 2) (v 0) (v 1) +
    rate F (p 2) (p 3) (v 1) (v 2) + rate F (p 3) (p 4) (v 2) (v 3) +
    rate F (p 4) (p 0) (v 3) (v 4) = 0 at he
  change rate F (p 1) (p 2) (v 0) (v 1) + rate F (p 2) (p 3) (v 1) (v 2) +
    rate F (p 3) (p 4) (v 2) (v 3) + rate F (p 4) (p 0) (v 3) (v 4) +
    rate F (p 0) (p 1) (v 4) (v 0) = 0
  linarith only [he]

lemma at_start {a b c : E} (F : C(E,ℝ)) :
    rate F b c (b-a) 0 = det a b c * tri F b b c := by
  simp only [rate,det,PiLp.sub_apply,PiLp.zero_apply]
  ring

lemma at_end {a b c : E} (F : C(E,ℝ)) :
    rate F a b 0 (c-b) = -det a b c * tri F a b b := by
  simp only [rate,det,PiLp.sub_apply,PiLp.zero_apply]
  ring

lemma zero_rate (x y : E) (F : C(E,ℝ)) : rate F x y 0 0 = 0 := by
  simp [rate,det]

lemma tangent_start (x y : E) (F : C(E,ℝ)) : rate F x y (y-x) 0 = 0 := by
  simp [rate,det]

lemma tangent_end (x y : E) (F : C(E,ℝ)) : rate F x y 0 (y-x) = 0 := by
  simp [rate,det]

lemma first_edge (ho : ordered p) (h : ∀ v, speed F p v = 0) : EdgeZero F (p 0) (p 1) := by
  unfold ordered at ho
  constructor
  · have he := h ![p 0-p 4,0,0,0,0]
    rw [speed_eq] at he
    change rate F (p 0) (p 1) (p 0-p 4) 0 + rate F (p 1) (p 2) 0 0 +
      rate F (p 2) (p 3) 0 0 + rate F (p 3) (p 4) 0 0 +
      rate F (p 4) (p 0) 0 (p 0-p 4) = 0 at he
    simp only [zero_rate,at_start,tangent_end,add_zero] at he
    have hd : 0 < det (p 4) (p 0) (p 1) := by
      rw [det_next (p 1) (p 4) (p 0),det_next (p 0) (p 1) (p 4)]
      exact ho.abe
    exact (mul_eq_zero.mp he).resolve_left hd.ne'
  · have he := h ![0,p 2-p 1,0,0,0]
    rw [speed_eq] at he
    change rate F (p 0) (p 1) 0 (p 2-p 1) + rate F (p 1) (p 2) (p 2-p 1) 0 +
      rate F (p 2) (p 3) 0 0 + rate F (p 3) (p 4) 0 0 +
      rate F (p 4) (p 0) 0 0 = 0 at he
    simp only [zero_rate,at_end,tangent_start,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr ho.abc.ne')

theorem all_edges (ho : ordered p) (h : ∀ v, speed F p v = 0) : AllEdges F p := by
  have h₁ := rotate_order ho
  have h₂ := rotate_order h₁
  have h₃ := rotate_order h₂
  have h₄ := rotate_order h₃
  exact ⟨first_edge ho h,first_edge h₁ (rotate_speed h),
    first_edge h₂ (rotate_speed (rotate_speed h)),first_edge h₃ (rotate_speed (rotate_speed (rotate_speed h))),
    first_edge h₄ (rotate_speed (rotate_speed (rotate_speed (rotate_speed h))))⟩

structure Critical (n : ℕ) (F : C(E,ℝ)) (p : Corners) : Prop where
  valid : Global n F
  limit : p ∈ closure family
  positive : 0 < area p
  negative : score F p < 0
  still : ∀ v, free p v → speed F p v = 0
  edges : ordered p → AllEdges F p

theorem Worst.critical (h : Worst n F p) : Critical n (calibrated p F) p := by
  obtain ⟨ha,hb,hc⟩ := h.calibration
  exact ⟨ha,h.limit,h.positive,hb,hc,fun ho => all_edges ho (fun v => hc v (free_of_ordered ho v))⟩

theorem Critical.returns [NeZero n] (h : Critical n F p) {V : Set Corners}
    (hv : IsOpen V) (hp : p ∈ V) :
    ∃ q, ordered q ∧ adjusted q ∈ V ∧ IsPentagon (polygon q) ∧ ¬ Published (polygon q) n := by
  let U := V ∩ {x | score F x < 0}
  have ho : IsOpen U := hv.inter (isOpen_lt (cont_score F) continuous_const)
  obtain ⟨x,hx,q,hq,rfl⟩ := mem_closure_iff.mp h.limit U ho ⟨hp,h.negative⟩
  obtain ⟨hP,hc⟩ := valid_body hq
  have hn := hx.2
  change score F (adjusted q) < 0 at hn
  rw [score_eq hP hc] at hn
  exact ⟨q,hq,hx.1,hP,fun hm => ((sign_iff hP).mpr hn).not_ge (h.valid.nonneg hP hm)⟩

theorem critical_iff :
    ¬ AllPentagons ↔ ∃ n : ℕ, 3 ≤ n ∧ n ≤ 5 ∧ ∃ F p, Critical n F p := by
  constructor
  · intro h
    obtain ⟨n,hn,hu,F,p,hp⟩ := worst_iff.mp h
    exact ⟨n,hn,hu,_,p,hp.critical⟩
  rintro ⟨n,hn,_,F,p,h⟩ hall
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨q,_,_,hp,hf⟩ := h.returns isOpen_univ (mem_univ _)
  exact hf (hall _ n ⟨hp.1,hp.2.1,hp.2.2.1⟩ hp.2.2.2 hn)

end PentMix.Table.Vary
