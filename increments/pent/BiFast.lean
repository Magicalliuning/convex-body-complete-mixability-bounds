import BiEval

/-! Fast `O(deg)` Möbius box-chart mapping and helper lemmas for bivariate
integer polynomials `Bi.Poly`. Maps any `(x, y) ∈ [0, ∞)²` to any rectangle
`[a, b] × [c, d]`, half-strip `[a, b] × [c, ∞)`, or shifted quadrant
`[a, ∞) × [c, ∞)` with zero rational denominators. -/
noncomputable section
namespace PentMix.Table.Param.BiFast
open PentMix.Table.Param PentMix.Table.Param.Bi

/-- Multiply `p` by the linear factor `a + b * x`. -/
def mulLin (a b : ℤ) (p : Vec) : Vec :=
  add (scale a p) (0 :: scale b p)

lemma atR_mulLin (x : ℝ) (a b : ℤ) (p : Vec) :
    atR x (mulLin a b p) = ((a : ℝ) + (b : ℝ) * x) * atR x p := by
  rw [mulLin, add_eval, scale_eval, atR, scale_eval, Int.cast_zero]
  ring

/-- Compute `(c + d * x)^n`. -/
def powLin (c d : ℤ) : ℕ → Vec
  | 0 => [1]
  | m + 1 => mulLin c d (powLin c d m)

lemma atR_powLin (x : ℝ) (c d : ℤ) : ∀ n : ℕ,
    atR x (powLin c d n) = ((c : ℝ) + (d : ℝ) * x) ^ n
  | 0 => by simp [powLin, atR]
  | n + 1 => by rw [powLin, atR_mulLin, atR_powLin x c d n, pow_succ']

/-- Compute `∑_i p[i] * (a + b*x)^i * (c + d*x)^(M - i)`. -/
def subst1 (a b c d : ℤ) : Vec → ℕ → Vec
  | [], _ => []
  | k :: _, 0 => [k]
  | k :: rest, m + 1 =>
    add (scale k (powLin c d (m + 1))) (mulLin a b (subst1 a b c d rest m))

lemma atR_subst1 (x : ℝ) (a b c d : ℤ) (hden : (c : ℝ) + (d : ℝ) * x ≠ 0) :
    ∀ (p : Vec) (M : ℕ), p.length ≤ M + 1 →
      atR x (subst1 a b c d p M) =
        ((c : ℝ) + (d : ℝ) * x) ^ M *
          atR (((a : ℝ) + (b : ℝ) * x) / ((c : ℝ) + (d : ℝ) * x)) p := by
  intro p M hlen
  induction p generalizing M with
  | nil => simp [subst1, atR]
  | cons k rest ih =>
    cases M with
    | zero =>
      cases rest with
      | nil => simp [subst1, atR]
      | cons _ _ => simp at hlen
    | succ m =>
      have hrl : rest.length ≤ m + 1 := by simpa using hlen
      rw [subst1, add_eval, scale_eval, atR_powLin, atR_mulLin, ih m hrl, atR]
      field_simp [hden]
      ring

/-- Multiply a `Bi.Poly` (outer = `x`, inner = `y`) by `(a + b * y)` on the inner variable. -/
def mulLinY (a b : ℤ) (p : Poly) : Poly := p.map (mulLin a b)

lemma val_mulLinY (x y : ℝ) (a b : ℤ) (p : Poly) :
    val x y (mulLinY a b p) = ((a : ℝ) + (b : ℝ) * y) * val x y p := by
  induction p with
  | nil => simp [mulLinY, val]
  | cons u p ih =>
    rw [mulLinY, List.map_cons, val, atR_mulLin, val, show p.map (mulLin a b) = mulLinY a b p from rfl, ih]
    ring

/-- Multiply a `Bi.Poly` by `(a + b * x)` on the outer variable. -/
def mulLinX (a b : ℤ) (p : Poly) : Poly :=
  plus (p.map (scale a)) ([] :: p.map (scale b))

lemma val_map_scale (x y : ℝ) (a : ℤ) (p : Poly) :
    val x y (p.map (scale a)) = (a : ℝ) * val x y p := by
  induction p with
  | nil => simp [val]
  | cons u p ih => rw [List.map_cons, val, scale_eval, ih, val]; ring

lemma val_mulLinX (x y : ℝ) (a b : ℤ) (p : Poly) :
    val x y (mulLinX a b p) = ((a : ℝ) + (b : ℝ) * x) * val x y p := by
  rw [mulLinX, plus_apply, val_map_scale, val, atR, val_map_scale]
  ring

/-- Compute `(c + d * x)^n` as a `Bi.Poly`. -/
def powLinX (c d : ℤ) : ℕ → Poly
  | 0 => [[1]]
  | m + 1 => mulLinX c d (powLinX c d m)

lemma val_powLinX (x y : ℝ) (c d : ℤ) : ∀ n : ℕ,
    val x y (powLinX c d n) = ((c : ℝ) + (d : ℝ) * x) ^ n
  | 0 => by simp [powLinX, val, atR]
  | n + 1 => by rw [powLinX, val_mulLinX, val_powLinX x y c d n, pow_succ']

/-- Full bivariate Möbius chart substitution:
maps `P(s, t)` (with `s`-degree `≤ Mx`, `t`-degree `≤ My`) to
  `(c1 + d1*x)^Mx * (c2 + d2*y)^My * P((a1+b1*x)/(c1+d1*x), (a2+b2*y)/(c2+d2*y))`. -/
def substX (a b c d : ℤ) : Poly → ℕ → Poly
  | [], _ => []
  | u :: _, 0 => [u]
  | u :: rest, m + 1 =>
    plus (times [u] (powLinX c d (m + 1))) (mulLinX a b (substX a b c d rest m))

lemma val_substX (x y : ℝ) (a b c d : ℤ) (hden : (c : ℝ) + (d : ℝ) * x ≠ 0) :
    ∀ (p : Poly) (M : ℕ), p.length ≤ M + 1 →
      val x y (substX a b c d p M) =
        ((c : ℝ) + (d : ℝ) * x) ^ M *
          val (((a : ℝ) + (b : ℝ) * x) / ((c : ℝ) + (d : ℝ) * x)) y p := by
  intro p M hlen
  induction p generalizing M with
  | nil => simp [substX, val]
  | cons u rest ih =>
    cases M with
    | zero =>
      cases rest with
      | nil => simp [substX, val]
      | cons _ _ => simp at hlen
    | succ m =>
      have hrl : rest.length ≤ m + 1 := by simpa using hlen
      rw [substX, plus_apply, times_apply, val_powLinX, val_mulLinX, ih m hrl]
      rw [show val x y [u] = atR y u by simp [val]]
      rw [val]
      field_simp [hden]
      ring

/-- First substitute `y` on every inner vector, then substitute `x`. -/
def substXY (a1 b1 c1 d1 : ℤ) (Mx : ℕ) (a2 b2 c2 d2 : ℤ) (My : ℕ) (p : Poly) : Poly :=
  substX a1 b1 c1 d1 (p.map fun u => subst1 a2 b2 c2 d2 u My) Mx

lemma val_substXY (x y : ℝ)
    (a1 b1 c1 d1 : ℤ) (Mx : ℕ) (hd1 : (c1 : ℝ) + (d1 : ℝ) * x ≠ 0)
    (a2 b2 c2 d2 : ℤ) (My : ℕ) (hd2 : (c2 : ℝ) + (d2 : ℝ) * y ≠ 0)
    (p : Poly) (hMx : p.length ≤ Mx + 1) (hMy : ∀ u ∈ p, u.length ≤ My + 1) :
    val x y (substXY a1 b1 c1 d1 Mx a2 b2 c2 d2 My p) =
      ((c1 : ℝ) + (d1 : ℝ) * x) ^ Mx * ((c2 : ℝ) + (d2 : ℝ) * y) ^ My *
        val (((a1 : ℝ) + (b1 : ℝ) * x) / ((c1 : ℝ) + (d1 : ℝ) * x))
            (((a2 : ℝ) + (b2 : ℝ) * y) / ((c2 : ℝ) + (d2 : ℝ) * y)) p := by
  unfold substXY
  rw [val_substX x y a1 b1 c1 d1 hd1 _ Mx (by simpa using hMx)]
  have hmap : ∀ (q : Poly), (∀ u ∈ q, u.length ≤ My + 1) →
      ∀ s : ℝ, val s y (q.map fun u => subst1 a2 b2 c2 d2 u My) =
        ((c2 : ℝ) + (d2 : ℝ) * y) ^ My *
          val s (((a2 : ℝ) + (b2 : ℝ) * y) / ((c2 : ℝ) + (d2 : ℝ) * y)) q := by
    intro q hq s
    induction q with
    | nil => simp [val]
    | cons u rest ih =>
      have hu := hq u (by simp)
      have hr : ∀ v ∈ rest, v.length ≤ My + 1 := fun v hv => hq v (by simp [hv])
      rw [List.map_cons, val, atR_subst1 y a2 b2 c2 d2 hd2 u My hu, ih hr, val]
      ring
  rw [hmap p hMy]
  ring

/-- Nonnegativity certificate for `p` on any box via `substXY` and `decide +kernel`. -/
theorem nonneg_on_chart (p q : Poly)
    (a1 b1 c1 d1 : ℤ) (Mx : ℕ) (a2 b2 c2 d2 : ℤ) (My : ℕ)
    (hMx : p.length ≤ Mx + 1) (hMy : ∀ u ∈ p, u.length ≤ My + 1)
    (heq : Bi.eq (substXY a1 b1 c1 d1 Mx a2 b2 c2 d2 My p) q = true)
    (hnn : nn q = true)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd1 : 0 < (c1 : ℝ) + (d1 : ℝ) * x) (hd2 : 0 < (c2 : ℝ) + (d2 : ℝ) * y) :
    0 ≤ val (((a1 : ℝ) + (b1 : ℝ) * x) / ((c1 : ℝ) + (d1 : ℝ) * x))
            (((a2 : ℝ) + (b2 : ℝ) * y) / ((c2 : ℝ) + (d2 : ℝ) * y)) p := by
  have hv := val_substXY x y a1 b1 c1 d1 Mx hd1.ne' a2 b2 c2 d2 My hd2.ne' p hMx hMy
  rw [Bi.verified _ _ heq x y] at hv
  have hq : 0 ≤ val x y q := Bi.nonneg q hnn hx hy
  have hfac : 0 < ((c1 : ℝ) + (d1 : ℝ) * x) ^ Mx * ((c2 : ℝ) + (d2 : ℝ) * y) ^ My := by positivity
  nlinarith only [hv, hq, hfac]

/-- Scaled dot product helper for `List Poly`. -/
def dotPoly : List Poly → List Poly → Poly
  | [], _ => []
  | _, [] => []
  | a :: ps, b :: qs => plus (times a b) (dotPoly ps qs)

lemma val_dotPoly (x y : ℝ) : ∀ ps qs : List Poly,
    val x y (dotPoly ps qs) = (List.zipWith (fun p q => val x y p * val x y q) ps qs).sum
  | [], _ => by simp [dotPoly, val]
  | _ :: _, [] => by simp [dotPoly, val]
  | a :: ps, b :: qs => by simp [dotPoly, plus_apply, times_apply, val_dotPoly x y ps qs]

end PentMix.Table.Param.BiFast
