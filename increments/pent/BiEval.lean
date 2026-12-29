import ExtendRay

/- Exact sign and identity certificates on a two-variable positive
quadrant. The outer list is indexed by powers of x, the inner lists
by powers of y. Right padding by zero is immaterial. -/
namespace PentMix.Table.Param.Bi

abbrev Poly := List Vec

def plus : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p, b::q => add a b :: plus p q

def minus (p : Poly) := p.map neg

def times : Poly → Poly → Poly
  | [], _ => []
  | a::p, q => plus (q.map (mul a)) ([] :: times p q)

def nn (p : Poly) : Bool := p.all good
def pp (p : Poly) : Bool := nn p && p.any definite
def eq (p q : Poly) : Bool := (plus p (minus q)).all (fun u => u.all (fun x => x == 0))

noncomputable def val (x y : ℝ) : Poly → ℝ
  | [] => 0
  | u::p => atR y u + x * val x y p

variable {x y : ℝ}

lemma plus_apply (x y : ℝ) (p q : Poly) :
    val x y (plus p q) = val x y p + val x y q := by
  induction p generalizing q with
  | nil => simp [plus,val]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,val]
    | cons b q =>
      rw [plus,val,add_eval,ih,val,val]
      ring

lemma minus_apply (x y : ℝ) (p : Poly) : val x y (minus p) = -val x y p := by
  induction p with
  | nil => simp [minus,val]
  | cons a p ih =>
    change val x y (neg a :: minus p) = _
    rw [val,neg_eval,ih,val]
    ring

lemma shift_apply (x y : ℝ) (u : Vec) (p : Poly) :
    val x y (p.map (mul u)) = atR y u * val x y p := by
  induction p with
  | nil => simp [val]
  | cons a p ih =>
    rw [List.map_cons,val,mul_eval,ih,val]
    ring

lemma times_apply (x y : ℝ) (p q : Poly) : val x y (times p q) = val x y p * val x y q := by
  induction p with
  | nil => simp [times,val]
  | cons a p ih =>
    rw [times,plus_apply,shift_apply,val,atR,ih,val]
    ring

lemma zero (p : Poly) (h : p.all (fun u => u.all (fun x => x == 0)) = true)
    (x y : ℝ) : val x y p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    rw [val,zero_eval _ h.1,ih h.2]
    ring

lemma verified (p q : Poly) (h : eq p q = true) (x y : ℝ) : val x y p = val x y q := by
  have he := zero (plus p (minus q)) h x y
  rw [plus_apply,minus_apply] at he
  linarith only [he]

lemma product (p q r : Poly) (h : eq (times p q) r = true) (x y : ℝ) :
    val x y p * val x y q = val x y r := by
  rw [← times_apply]
  exact verified _ _ h _ _

lemma nonneg (p : Poly) (h : nn p = true) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ val x y p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    rw [nn,List.all_cons,Bool.and_eq_true] at h
    rw [val]
    exact add_nonneg (Param.nonneg _ h.1 hy) (mul_nonneg hx (ih h.2))

lemma pos (p : Poly) (h : pp p = true) (hx : 0 < x) (hy : 0 < y) :
    0 < val x y p := by
  induction p with
  | nil => simp [pp] at h
  | cons a p ih =>
    rw [pp,nn,List.all_cons,List.any_cons,Bool.and_eq_true,Bool.and_eq_true,
      Bool.or_eq_true] at h
    rw [val]
    rcases h.2 with hl|hr
    · exact add_pos_of_pos_of_nonneg (strictly _ hl hy) (mul_nonneg hx.le (nonneg _ h.1.2 hx.le hy.le))
    exact add_pos_of_nonneg_of_pos (Param.nonneg _ h.1.1 hy.le)
      (mul_pos hx (ih (by rw [pp,nn,h.1.2,hr]; rfl)))

lemma le (p q : Poly) (h : nn (plus q (minus p)) = true)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : val x y p ≤ val x y q := by
  have he := nonneg _ h hx hy
  rw [plus_apply,minus_apply] at he
  linarith only [he]

end PentMix.Table.Param.Bi
