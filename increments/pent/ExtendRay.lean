import BevelTransport

/- Sign checks on the open ray also allow polynomials vanishing at
one endpoint. Interior endpoints of the pentagon family follow by
closedness after returning to unit scale. -/
namespace PentMix.Table.Param
open Set

def definite (p : Vec) : Bool := good p && p.any (fun x => decide (0 < x))

lemma strictly (p : Vec) (hp : definite p = true) {t : ℝ} (ht : 0 < t) :
    0 < atR t p := by
  induction p with
  | nil => simp [definite] at hp
  | cons a p ih =>
    simp only [definite,good,List.all_cons,List.any_cons,Bool.and_eq_true,
      Bool.or_eq_true] at hp
    have ha : (0:ℝ) ≤ a := by exact_mod_cast (show 0 ≤ a from of_decide_eq_true hp.1.1)
    rw [atR]
    rcases hp.2 with hl|hr
    · exact add_pos_of_pos_of_nonneg (by exact_mod_cast (show 0 < a from of_decide_eq_true hl))
        (mul_nonneg ht.le (nonneg p hp.1.2 ht.le))
    apply add_pos_of_nonneg_of_pos ha
    exact mul_pos ht (ih (by rw [definite,good,hp.1.2,hr]; rfl))

lemma open_transfer {a b p : ℝ} {n : ℕ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) [NeZero n]
    {R S : ℝ → ℝ} (h₁ : ∀ t, 0 < t → 0 < S t ∧ S t < R t)
    (h₂ : ∀ t : ℝ, S t * (1+t) = R t * (a+b*t))
    (h₃ : ∀ t, 0 < t → Published (shape (R t) (S t)) n)
    (hp : 0 < p) (hq : p < 1) (hx : p ∈ Icc a b) :
    Published (shape 1 p) n := by
  apply extend_chart ha hb hab _ hp hq hx
  intro x hw
  have hl := sub_pos.mpr hw.1
  have hr := sub_pos.mpr hw.2
  let t := (x-a)/(b-x)
  have ht : 0 < t := div_pos hl hr
  apply unit_of_scaled ((h₁ t ht).1.trans (h₁ t ht).2) _ (h₃ t ht)
  have he : a+b*t=x*(1+t) := by unfold t;field_simp;ring
  apply mul_right_cancel₀ (by linarith only [ht] : 1+t ≠ 0)
  rw [h₂,he,mul_assoc]

end PentMix.Table.Param
