import Residual

/- Vertical sections and their transposes, with pointwise tests only.
The partner-line slope never has to be selected measurably. -/
noncomputable section
open MeasureTheory Set CentralInterval SquareFan
namespace ParaShell

def row (F : Plane → ℝ) (s z : ℝ) := F (s,z)
def tr (F : Plane → ℝ) (x : Plane) := F x.swap
def V (F : Plane → ℝ) (s : ℝ) := U (row F s)
def av (F : Plane → ℝ) := U (V F)
def VB (p : ℝ) (F : Plane → ℝ) (s : ℝ) := B p (row F s)
def VL (p : ℝ) (F : Plane → ℝ) (s : ℝ) := L p (row F s)
def VR (p : ℝ) (F : Plane → ℝ) (s : ℝ) := R p (row F s)

def Good (F : Plane → ℝ) : Prop :=
  ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a+b+c = 0 → 0 ≤ F a + F b + F c

variable {F : Plane → ℝ} {p q s t u : ℝ}

lemma row_c (hc : Continuous F) (s : ℝ) : Continuous (row F s) := by
  unfold row
  fun_prop

lemma tr_c (hc : Continuous F) : Continuous (tr F) := hc.comp continuous_swap
lemma V_c (hc : Continuous F) : Continuous (V F) := U_cont (row F) hc
lemma VB_c (hc : Continuous F) (p : ℝ) : Continuous (VB p F) := by
  apply U_cont (fun s u => tent p u * F (s,loc p u))
  have := tent_cont p
  have := loc_cont p
  fun_prop
lemma VL_c (hc : Continuous F) (p : ℝ) : Continuous (VL p F) := by
  apply U_cont (fun s z => ell p z * F (s,z))
  have := ell_cont p
  fun_prop
lemma VR_c (hc : Continuous F) (p : ℝ) : Continuous (VR p F) :=
  (VB_c hc p).sub (VL_c hc p)

lemma av_flip (hc : Continuous F) : av F = av (tr F) := U_swap (row F) hc
lemma av_eq (hc : Continuous F) : av F = ∫ x, F x ∂uniformQ := (U_square hc).symm

lemma Good.flip (h : Good F) : Good (tr F) := by
  intro a ha b hb c hc he
  exact h a.swap ⟨ha.2,ha.1⟩ b.swap ⟨hb.2,hb.1⟩ c.swap ⟨hc.2,hc.1⟩
    (congrArg Prod.swap he)

lemma Good.sections (h : Good F) (hs : s ∈ J) (ht : t ∈ J) (hu : u ∈ J) (he : s+t+u=0) :
    ∀ x ∈ J, ∀ y ∈ J, ∀ z ∈ J, x+y+z = 0 → 0 ≤ row F s x + row F t y + row F u z := by
  intro x hx y hy z hz hz'
  exact h (s,x) ⟨hs,hx⟩ (t,y) ⟨ht,hy⟩ (u,z) ⟨hu,hz⟩ (Prod.ext he hz')

lemma Good.vert (h : Good F) (hc : Continuous F) : Triple 1 (V F) := by
  intro s hs t ht u hu he
  exact U_family (row_c hc _) (row_c hc _) (row_c hc _) (h.sections hs ht hu he)

lemma Good.avg (h : Good F) (hc : Continuous F) : 0 ≤ av F :=
  U_triple (V_c hc) (h.vert hc)

lemma Good.range (h : Good F) (hc : Continuous F) (hq : |q| ≤ 11/20)
    (hs : s ∈ J) (ht : t ∈ J) (hu : u ∈ J) (he : s+t+u=0) :
    -(6/5)*(2*(V F s + V F t + V F u)) ≤ VR q F s ∧
    VR q F s ≤ 7/10*(2*(V F s + V F t + V F u)) :=
  residual hq (row_c hc _) (row_c hc _) (row_c hc _) (h.sections hs ht hu he)

lemma outer_bound {d : ℝ → ℝ} {a b : ℝ} (hc : Continuous F) (hd : Continuous d)
    (h : ∀ s ∈ J, ∀ t ∈ J, ∀ u ∈ J, s+t+u=0 →
      d s ≤ (a + b*s)*(2*(V F s + V F t + V F u))) :
    U d ≤ 6*a*av F := by
  have hv := V_c hc
  have hv' : Continuous (fun x => 6*a*V F x) := by fun_prop
  have ht : Triple 1 (fun x => 6*a*V F x-d x) := by
    intro s hs t ht u hu he
    have hz := congrArg (fun w => b*w*(2*(V F s+V F t+V F u))) he
    linarith only [hz,h s hs t ht u hu he,h t ht u hu s hs (by linarith only [he]),
      h u hu s hs t ht (by linarith only [he])]
  have hm := U_triple (show Continuous (fun x => 6*a*V F x-d x) from hv'.sub hd) ht
  rw [U_sub hv' hd,U_mul] at hm
  exact sub_nonneg.mp hm

lemma first_residual (hc : Continuous F) (h : Good F) (hp : |p| ≤ 11/20)
    (hq : |q| ≤ 11/20) :
    B p (VR q F) ≤ 13/5 * (6*(7/10) * av F) := by
  have hd := VR_c hc q
  let d := fun x => max (VR q F x) 0
  have hd' : Continuous d := hd.max continuous_const
  refine (B_le hp hd hd' (fun _ _ => le_max_right _ _) (fun _ _ => le_max_left _ _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply outer_bound (b := 0) hc hd'
  intro s hs t ht u hu he
  rw [zero_mul,add_zero]
  exact max_le (h.range hc hq hs ht hu he).2
    (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (h.vert hc s hs t ht u hu he)))

lemma ell_limit (hq : |q| ≤ 11/20) (hs : s ∈ J) :
    max (-(ell q s)) 0 ≤ 13/40*(1 + (20/11)*q*s) := by
  have hb := abs_le.mp (show |q*s| ≤ 11/20 by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hs)).trans hq)
  unfold ell
  exact max_le (by linarith) (by linarith)

lemma second_residual (hc : Continuous F) (h : Good F) (hp : |p| ≤ 11/20)
    (hq : |q| ≤ 11/20) :
    L q (VR p F) ≤ 6*(527/400)*av F := by
  apply outer_bound (d := fun s => ell q s * VR p F s)
    (b := (-(7/10)*3+(7/10+6/5)*(13/40)*(20/11))*q) hc
    ((ell_cont q).mul (VR_c hc p))
  intro s hs t ht u hu he
  have hb := h.range hc hp hs ht hu he
  let w := 2*(V F s+V F t+V F u)
  have hn : 0 ≤ w := mul_nonneg (by norm_num) (h.vert hc s hs t ht u hu he)
  have hl : -(6/5*w) ≤ VR p F s := by rw [← neg_mul]; exact hb.1
  have hh := SquareBudget.positive_part (c := ell q s) hl (show VR p F s ≤ 7/10*w from hb.2)
  have he' := mul_le_mul_of_nonneg_left (ell_limit hq hs) (show 0 ≤ 7/10*w + 6/5*w by positivity)
  unfold ell at *
  unfold w at *
  linarith only [hh,he']

end ParaShell
