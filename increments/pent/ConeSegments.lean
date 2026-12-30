import OrbitSides

/-! Pair two balanced endpoint configurations. The complete segment
between them contributes just two first-primitive values per side slot. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Vary

variable {p : Corners} {n : ℕ} {F : C(E,ℝ)} {d : ℝ}

theorem line_difference (F : C(E,ℝ)) (a b : E) {s t : ℝ} (h : s ≠ t) :
    lineTri F a b s s t + lineTri F a b s t t =
      (slope F a b t-slope F a b s)/(t-s) := by
  have h₁ := line_repeated F a b s t
  have h₂ := line_repeated F a b t s
  rw [line_cycle F a b s t t] at h₂
  apply (eq_div_iff (sub_ne_zero.mpr h.symm)).mpr
  apply mul_left_cancel₀ (sub_ne_zero.mpr h.symm)
  linear_combination h₁+h₂

structure ChordRow (p : Corners) (n : ℕ) where
  edge : Fin n → Fin 5
  s : Fin n → ℝ
  t : Fin n → ℝ
  distinct : ∀ j, s j ≠ t j
  first : ∑ j, site p (edge j) (s j) = 0
  second : ∑ j, site p (edge j) (t j) = 0

def ChordRow.initial (w : ChordRow p n) : SideRows p n :=
  ⟨w.edge,w.s,w.s,w.t,fun j => Or.inr (w.distinct j),w.first,w.first,w.second⟩

def ChordRow.finalRow (w : ChordRow p n) : SideRows p n :=
  ⟨w.edge,w.s,w.t,w.t,fun j => Or.inl (w.distinct j),w.first,w.second,w.second⟩

def ChordRow.eval (w : ChordRow p n) (D : SideData) :=
  ∑ j, (D (w.edge j) (w.t j)-D (w.edge j) (w.s j))/(w.t j-w.s j)

lemma both_halves (p : Corners) (w : ChordRow p n) (F : C(E,ℝ)) :
    w.initial.eval (heights F p) (slopes F p) + w.finalRow.eval (heights F p) (slopes F p) =
      w.eval (slopes F p) := by
  rw [SideRows.eval,SideRows.eval,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let a := p (w.edge i)
  let b := p (Rim.turn (w.edge i))
  exact (congrArg₂ (· + ·) (knots_eval F a b (w.initial.nonconstant i))
    (knots_eval F a b (w.finalRow.nonconstant i))).trans (line_difference F a b (w.distinct i))

def radial (p : Corners) (D : SideData) :=
  ∑ i, det 0 (p i) (p (Rim.turn i)) * D i 1

lemma radial_eq (p : Corners) (F : C(E,ℝ)) : radial p (slopes F p) = coneSum p F := by
  simp only [radial,slopes,slope,lineTri,one_mul,along_zero,along_one,coneSum]

theorem OrbitPrice.segment (h : OrbitPrice n p F d) (ho : ordered p) (hn : 0 < n) :
    ∃ D : SideData, (∀ i, D i 0 = 0) ∧ radial p D = 0 ∧
      ∀ w : ChordRow p n, 0 < w.eval D := by
  refine ⟨slopes F p,fun i => (origin_zero F p i).2,?_,?_⟩
  · rw [radial_eq,cone_eq_speed,h.fixed]
  intro w
  rw [← both_halves p w F]
  exact add_pos (price_side_pos ho hn h.positive h.margin _)
    (price_side_pos ho hn h.positive h.margin _)

theorem segment_certificate [NeZero n] (ho : ordered p) (hz : center p = 0)
    {ι : Type} [Fintype ι] (w : ι → ChordRow p n) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hk : ∃ i, 0 < a i)
    (he : ∀ D, (∀ i, D i 0 = 0) → ∑ i, a i * (w i).eval D = radial p D) :
    Published (polygon p) n := by
  by_contra h
  obtain ⟨F,d,hF⟩ := orbit_failure ho hz h
  obtain ⟨D,h₀,hr,hp⟩ := hF.segment ho (NeZero.pos n)
  obtain ⟨k,hk⟩ := hk
  have ht : 0 < ∑ i, a i * (w i).eval D :=
    Finset.sum_pos' (fun i _ => mul_nonneg (ha i) (hp _).le)
      ⟨k,Finset.mem_univ _,mul_pos hk (hp _)⟩
  rw [he D h₀,hr] at ht
  exact lt_irrefl _ ht

end PentMix.Table.Vary
