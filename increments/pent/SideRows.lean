import SideJet
import EdgeMixture

/-! Linear tests involving side coordinates only. Each interior knot on
a labeled side needs at most two real unknowns, regardless of the tuple count. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Vary

variable {p : Corners} {n : ℕ} {F : C(E,ℝ)} {d : ℝ}

def repeated (H D : ℝ → ℝ) (s t : ℝ) :=
  (H t - H s - (t-s)*D s)/(t-s)^2

def knots (H D : ℝ → ℝ) (r s t : ℝ) :=
  if r=s then repeated H D s t
  else if s=t then repeated H D s r
  else if t=r then repeated H D r s
  else ((t-s)*H r - (t-r)*H s + (s-r)*H t) / ((s-r)*(t-s)*(t-r))

lemma repeated_eval (F : C(E,ℝ)) (a b : E) {s t : ℝ} (h : s ≠ t) :
    repeated (height F a b) (slope F a b) s t = lineTri F a b s s t := by
  unfold repeated
  rw [← line_repeated,mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h.symm))]

theorem knots_eval (F : C(E,ℝ)) (a b : E) {r s t : ℝ} (h : r ≠ s ∨ s ≠ t) :
    knots (height F a b) (slope F a b) r s t = lineTri F a b r s t := by
  unfold knots
  split_ifs with h₁ h₂ h₃
  · subst r
    exact repeated_eval F a b (h.resolve_left (not_not.mpr rfl))
  · subst t
    rw [repeated_eval F a b (Ne.symm h₁),line_cycle]
  · subst t
    rw [repeated_eval F a b h₁,line_swap F a b r s r]
  · rw [← line_distinct]
    exact mul_div_cancel_left₀ _ (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr (Ne.symm h₁)) (sub_ne_zero.mpr (Ne.symm h₂))) (sub_ne_zero.mpr h₃))

def site (p : Corners) (i : Fin 5) := along (p i) (p (Rim.turn i))

structure SideRows (p : Corners) (n : ℕ) where
  edge : Fin n → Fin 5
  r : Fin n → ℝ
  s : Fin n → ℝ
  t : Fin n → ℝ
  nonconstant : ∀ j, r j ≠ s j ∨ s j ≠ t j
  first : ∑ j, site p (edge j) (r j) = 0
  second : ∑ j, site p (edge j) (s j) = 0
  third : ∑ j, site p (edge j) (t j) = 0

abbrev SideData := Fin 5 → ℝ → ℝ
def pinned (H D : SideData) : Prop :=
  ∀ i, H i 0 = 0 ∧ D i 0 = 0 ∧ H i 1 = 0 ∧ D i 1 = 0

def SideRows.eval (w : SideRows p n) (H D : SideData) :=
  ∑ j, knots (H (w.edge j)) (D (w.edge j)) (w.r j) (w.s j) (w.t j)

def heights (F : C(E,ℝ)) (p : Corners) : SideData :=
  fun i => height F (p i) (p (Rim.turn i))
def slopes (F : C(E,ℝ)) (p : Corners) : SideData :=
  fun i => slope F (p i) (p (Rim.turn i))

lemma AllEdges.pinned (h : AllEdges F p) : Vary.pinned (heights F p) (slopes F p) :=
  fun i => edge_jets (h.at_turn i)

theorem Margin.side_rows (hf : Margin n F d) (w : SideRows p n) :
    volume.real S * ((n:ℝ)*d) ≤ w.eval (heights F p) (slopes F p) := by
  let A := fun j => site p (w.edge j) (w.r j)
  let B := fun j => site p (w.edge j) (w.s j)
  let C' := fun j => site p (w.edge j) (w.t j)
  have ha : ∑ j, A j = 0 := w.first
  have hb : ∑ j, B j = 0 := w.second
  have hc : ∑ j, C' j = 0 := w.third
  have he : w.eval (heights F p) (slopes F p) = ∑ j, tri F (A j) (B j) (C' j) := by
    apply Finset.sum_congr rfl
    intro j _
    exact knots_eval F _ _ (w.nonconstant j)
  have hi (j : Fin n) : Integrable (fun u => F (pt (A j) (B j) (C' j) u)) (volume.restrict S) :=
    (F.continuous.comp (cont_pt _ _ _)).continuousOn.integrableOn_compact compact_S
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact compact_S.measure_lt_top⟩
  rw [he]
  unfold tri
  rw [← integral_finsetSum _ (f:=fun j u => F (pt (A j) (B j) (C' j) u)) (fun j _ => hi j)]
  have hl : volume.real S * ((n:ℝ)*d) = ∫ _u in S, (n:ℝ)*d := by
    rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul]
  rw [hl]
  apply integral_mono (integrable_const _) (integrable_finsetSum _ (fun i _ => hi i))
  intro u
  apply hf
  simp only [pt,Finset.sum_add_distrib,← Finset.smul_sum,ha,hb,hc,smul_zero,add_zero]

end PentMix.Table.Vary
