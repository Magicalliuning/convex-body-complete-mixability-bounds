import AreaResidual

/- A kernel-checkable verifier for univariate identities on a ray.
The list stores integer coefficients starting with the constant. -/
namespace PentMix.Table.Param

abbrev Vec := List ℤ

def add : Vec → Vec → Vec
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b) :: add p q

def neg (p : Vec) : Vec := p.map (fun a => -a)
def scale (a : ℤ) (p : Vec) : Vec := p.map (fun b => a*b)

def mul : Vec → Vec → Vec
  | [], _ => []
  | a::p, q => add (scale a q) (0 :: mul p q)

def same (p q : Vec) : Bool := (add p (neg q)).all (fun x => x == 0)
def good (p : Vec) : Bool := p.all (fun x => decide (0 ≤ x))
def strong (p : Vec) : Bool := decide (0 < p.headD 0) && good p

noncomputable def atR (t : ℝ) : Vec → ℝ
  | [] => 0
  | a::p => (a:ℝ)+t*atR t p

variable {p q : Vec} {t : ℝ}

lemma add_eval (t : ℝ) (p q : Vec) : atR t (add p q) = atR t p + atR t q := by
  induction p generalizing q with
  | nil => simp [add,atR]
  | cons a p ih =>
    cases q with
    | nil => simp [add,atR]
    | cons b q =>
      rw [add,atR,atR,atR,ih,Int.cast_add]
      ring

lemma neg_eval (t : ℝ) (p : Vec) : atR t (neg p) = -atR t p := by
  induction p with
  | nil => simp [neg,atR]
  | cons a p ih =>
    change atR t (-a::neg p) = _
    rw [atR,atR,ih,Int.cast_neg]
    ring

lemma scale_eval (t : ℝ) (a : ℤ) (p : Vec) : atR t (scale a p) = (a:ℝ)*atR t p := by
  induction p with
  | nil => simp [scale,atR]
  | cons b p ih =>
    change atR t (a*b::scale a p) = _
    rw [atR,atR,ih,Int.cast_mul]
    ring

lemma mul_eval (t : ℝ) (p q : Vec) : atR t (mul p q) = atR t p * atR t q := by
  induction p with
  | nil => simp [mul,atR]
  | cons a p ih =>
    rw [mul,add_eval,scale_eval,atR,atR,ih,Int.cast_zero]
    ring

lemma zero_eval (p : Vec) (h : p.all (fun x => x == 0) = true) (t : ℝ) : atR t p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rw [atR,h.1,ih h.2]
    simp

lemma same_eval (p q : Vec) (h : same p q = true) (t : ℝ) : atR t p = atR t q := by
  have he := zero_eval (add p (neg q)) h t
  rw [add_eval,neg_eval] at he
  linarith only [he]

lemma prod_eval (p q z : Vec) (h : same (mul p q) z = true) (t : ℝ) :
    atR t p * atR t q = atR t z := by rw [← mul_eval]; exact same_eval _ _ h t

lemma nonneg (p : Vec) (hp : good p = true) (ht : 0 ≤ t) : 0 ≤ atR t p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    simp only [good,List.all_cons,Bool.and_eq_true] at hp
    rw [atR]
    have hp₀ : 0 ≤ a := of_decide_eq_true hp.1
    exact add_nonneg (by exact_mod_cast hp₀) (mul_nonneg ht (ih hp.2))

lemma positive (p : Vec) (hp : strong p = true) (ht : 0 ≤ t) : 0 < atR t p := by
  cases p with
  | nil => simp [strong] at hp
  | cons a p =>
    simp only [strong,good,List.all_cons,List.headD_cons,Bool.and_eq_true] at hp
    rw [atR]
    have hp₀ : 0 < a := of_decide_eq_true hp.1
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast hp₀) (mul_nonneg ht (nonneg _ hp.2.2 ht))

end PentMix.Table.Param
