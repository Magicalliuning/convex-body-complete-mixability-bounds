import SkewBody

/-! Common 3-copy geometry, fast shift/add polynomial substitution verifiers
(`fChart`, `adjOuter01`, `adjOuter1inf`, `adjInner01`, `adjInner1inf`), and
determinant signs on the band `0 < v < u < 1`, `u < v * (1 + u)`. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Skew3
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open Normalize Bi

/-! ### Fast shift/add bivariate polynomial substitution verifiers -/

def mul1q (r : Vec) : Vec := add r (0 :: r)
def mul2q (r : Vec) : Vec := add r (0 :: r.map (fun x => x + x))
def mulUN (P : Poly) : Poly := [] :: P
def mulUD (P : Poly) : Poly := plus P ([] :: P)
def mulVN (P : Poly) : Poly := [] :: P.map mul1q
def mulVD (P : Poly) : Poly := plus (P.map mul1q) ([] :: P.map mul2q)
def cScaleV (c : ℤ) (P : Poly) : Poly := P.map (scale c)

lemma map_dbl_eval (t : ℝ) (r : Vec) :
    atR t (r.map (fun x => x + x)) = 2 * atR t r := by
  induction r with
  | nil => simp [atR]
  | cons a rs ih =>
    rw [List.map_cons, atR, ih, atR, Int.cast_add]; ring

lemma mul1q_eval (t : ℝ) (r : Vec) : atR t (mul1q r) = (1 + t) * atR t r := by
  unfold mul1q; rw [add_eval, atR, Int.cast_zero]; ring

lemma mul2q_eval (t : ℝ) (r : Vec) : atR t (mul2q r) = (1 + 2 * t) * atR t r := by
  unfold mul2q; rw [add_eval, atR, Int.cast_zero, map_dbl_eval]; ring

lemma map_mul1q_eval (p q : ℝ) (P : Poly) :
    val p q (P.map mul1q) = (1 + q) * val p q P := by
  induction P with
  | nil => simp [val]
  | cons r rs ih => rw [List.map_cons, val, mul1q_eval, ih, val]; ring

lemma map_mul2q_eval (p q : ℝ) (P : Poly) :
    val p q (P.map mul2q) = (1 + 2 * q) * val p q P := by
  induction P with
  | nil => simp [val]
  | cons r rs ih => rw [List.map_cons, val, mul2q_eval, ih, val]; ring

lemma mulUN_eval (p q : ℝ) (P : Poly) : val p q (mulUN P) = p * val p q P := by
  simp [mulUN, val, atR]

lemma mulUD_eval (p q : ℝ) (P : Poly) : val p q (mulUD P) = (1 + p) * val p q P := by
  unfold mulUD; rw [plus_apply, val, atR]; ring

lemma mulVN_eval (p q : ℝ) (P : Poly) : val p q (mulVN P) = p * (1 + q) * val p q P := by
  unfold mulVN; rw [val, atR, map_mul1q_eval]; ring

lemma mulVD_eval (p q : ℝ) (P : Poly) :
    val p q (mulVD P) = (1 + p + q + 2 * p * q) * val p q P := by
  unfold mulVD; rw [plus_apply, val, atR, map_mul1q_eval, map_mul2q_eval]; ring

lemma cScaleV_eval (c : ℤ) (P : Poly) (p q : ℝ) :
    val p q (cScaleV c P) = (c : ℝ) * val p q P := by
  induction P with
  | nil => simp [cScaleV, val]
  | cons r rs ih => rw [cScaleV, List.map_cons, val, scale_eval,
      show rs.map (scale c) = cScaleV c rs from rfl, ih, val]; ring

def pPowVD : ℕ → Poly
  | 0 => [[1]]
  | n+1 => mulVD (pPowVD n)

lemma pPowVD_eval (p q : ℝ) (n : ℕ) :
    val p q (pPowVD n) = (1 + p + q + 2 * p * q)^n := by
  induction n with
  | zero => simp [pPowVD, val, atR]
  | succ n ih => rw [pPowVD, mulVD_eval, ih, pow_succ']

def rowMulUD : ℕ → Poly → Poly
  | 0, P => P
  | k+1, P => rowMulUD k (mulUD P)

lemma rowMulUD_eval (k : ℕ) (P : Poly) (p q : ℝ) :
    val p q (rowMulUD k P) = (1 + p)^k * val p q P := by
  induction k generalizing P with
  | zero => simp [rowMulUD]
  | succ k ih => rw [rowMulUD, ih, mulUD_eval, pow_succ']; ring

def rowMul1q : ℕ → Vec → Vec
  | 0, r => r
  | k+1, r => rowMul1q k (mul1q r)

lemma rowMul1q_eval (k : ℕ) (r : Vec) (t : ℝ) :
    atR t (rowMul1q k r) = (1 + t)^k * atR t r := by
  induction k generalizing r with
  | zero => simp [rowMul1q]
  | succ k ih => rw [rowMul1q, ih, mul1q_eval, pow_succ']; ring

def U_pq (p _q : ℝ) : ℝ := p / (1 + p)
def V_pq (p q : ℝ) : ℝ := p * (1 + q) / (1 + p + q + 2 * p * q)

lemma uDen_pos {p : ℝ} (hp : 0 < p) : 0 < 1 + p := by linarith
lemma vDen_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < 1 + p + q + 2 * p * q := by
  nlinarith only [hp, hq, mul_pos hp hq]

lemma atR_append_singleton (z : ℝ) (r : Vec) (c : ℤ) :
    atR z (r ++ [c]) = atR z r + (c : ℝ) * z^r.length := by
  induction r with
  | nil => simp [atR]
  | cons x rs ih => rw [List.cons_append, atR, ih, atR, List.length_cons, pow_succ']; ring

lemma val_append_singleton (x y : ℝ) (P : Poly) (r : Vec) :
    val x y (P ++ [r]) = val x y P + atR y r * x^P.length := by
  induction P with
  | nil => simp [val]
  | cons a ps ih => rw [List.cons_append, val, ih, val, List.length_cons, pow_succ']; ring

def fRowGo (acc dp : Poly) : Vec → Poly
  | [] => acc
  | c::r => fRowGo (plus (mulVN acc) (if c == 0 then [] else cScaleV c dp)) (mulVD dp) r

lemma fRowGo_eval (acc dp : Poly) (r : Vec) (k : ℕ) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hdp : val p q dp = (1 + p + q + 2 * p * q)^k) :
    val p q (fRowGo acc dp r) =
      (p * (1 + q))^r.length * val p q acc +
      (1 + p + q + 2 * p * q)^(k + r.length - 1) * atR (V_pq p q) r.reverse := by
  induction r generalizing acc dp k with
  | nil => simp [fRowGo, atR]
  | cons c rs ih =>
    rw [fRowGo, List.reverse_cons, atR_append_singleton, List.length_reverse]
    have hdp' : val p q (mulVD dp) = (1 + p + q + 2 * p * q)^(k + 1) := by
      rw [mulVD_eval, hdp, pow_succ']
    rw [ih _ _ (k + 1) hdp', plus_apply, mulVN_eval]
    have hc : val p q (if c == 0 then [] else cScaleV c dp) = (c : ℝ) * (1 + p + q + 2 * p * q)^k := by
      by_cases hz : c = 0
      · subst hz; simp [val]
      · simp [hz, cScaleV_eval, hdp]
    rw [hc]
    have hN : p * (1 + q) = V_pq p q * (1 + p + q + 2 * p * q) := by
      have hd : 1 + p + q + 2 * p * q ≠ 0 := (vDen_pos hp hq).ne'
      rw [V_pq]; field_simp
    have hpow : k + 1 + rs.length - 1 = k + rs.length := by omega
    have hpow2 : k + (rs.length + 1) - 1 = k + rs.length := by omega
    have hNpow : (p * (1 + q))^rs.length = (V_pq p q)^rs.length * (1 + p + q + 2 * p * q)^rs.length := by
      rw [← mul_pow, ← hN]
    rw [List.length_cons, hpow, hpow2, pow_succ, pow_add]
    linear_combination (c : ℝ) * (1 + p + q + 2 * p * q) ^ k * hNpow

def fRow (n : ℕ) (r : Vec) : Poly :=
  fRowGo [] (pPowVD (n + 1 - r.length)) r.reverse

lemma fRow_eval (n : ℕ) (r : Vec) (hlen : r.length ≤ n + 1) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    val p q (fRow n r) = (1 + p + q + 2 * p * q)^n * atR (V_pq p q) r := by
  unfold fRow
  rw [fRowGo_eval [] _ r.reverse (n + 1 - r.length) hp hq (pPowVD_eval p q _),
    List.length_reverse, List.reverse_reverse, show val p q [] = 0 from rfl, mul_zero, zero_add]
  cases r with
  | nil => simp [atR]
  | cons c rs =>
    have he : n + 1 - (c :: rs).length + (c :: rs).length - 1 = n := by
      simp only [List.length_cons] at hlen ⊢; omega
    rw [he]

def fChartGo (n : ℕ) (acc : Poly) (k : ℕ) : Poly → Poly
  | [] => acc
  | r::rs => fChartGo n (plus (mulUN acc) (rowMulUD k (fRow n r))) (k + 1) rs

lemma fChartGo_eval (n : ℕ) (acc : Poly) (k : ℕ) (P : Poly)
    (hrows : ∀ r ∈ P, r.length ≤ n + 1) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    val p q (fChartGo n acc k P) =
      p^P.length * val p q acc +
      (1 + p)^(k + P.length - 1) * (1 + p + q + 2 * p * q)^n * val (U_pq p q) (V_pq p q) P.reverse := by
  induction P generalizing acc k with
  | nil => simp [fChartGo, val]
  | cons r rs ih =>
    have hr := hrows r (List.mem_cons_self ..)
    have hrs : ∀ r' ∈ rs, r'.length ≤ n + 1 := fun r' h' => hrows r' (List.mem_cons_of_mem _ h')
    rw [fChartGo, List.reverse_cons, val_append_singleton, List.length_reverse,
      ih _ (k + 1) hrs, plus_apply, mulUN_eval, rowMulUD_eval, fRow_eval n r hr hp hq]
    have hU : p = U_pq p q * (1 + p) := by
      have hd : 1 + p ≠ 0 := (uDen_pos hp).ne'
      rw [U_pq]; field_simp
    have hpow : k + 1 + rs.length - 1 = k + rs.length := by omega
    have hpow2 : k + (rs.length + 1) - 1 = k + rs.length := by omega
    have hUpow : p^rs.length = (U_pq p q)^rs.length * (1 + p)^rs.length := by
      rw [← mul_pow, ← hU]
    rw [List.length_cons, hpow, hpow2, pow_succ, pow_add]
    linear_combination (1 + p) ^ k * (1 + p + q + 2 * p * q) ^ n * atR (V_pq p q) r * hUpow

def fChart (m n : ℕ) (P : Poly) : Poly :=
  fChartGo n [] (m + 1 - P.length) P.reverse

lemma fChart_eval (m n : ℕ) (P : Poly) (hm : P.length ≤ m + 1)
    (hn : ∀ r ∈ P, r.length ≤ n + 1) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    val p q (fChart m n P) =
      (1 + p)^m * (1 + p + q + 2 * p * q)^n * val (U_pq p q) (V_pq p q) P := by
  unfold fChart
  have hrev : ∀ r ∈ P.reverse, r.length ≤ n + 1 := fun r hr => hn r (List.mem_reverse.mp hr)
  rw [fChartGo_eval n [] (m + 1 - P.length) P.reverse hrev hp hq,
    List.length_reverse, List.reverse_reverse, show val p q [] = 0 from rfl, mul_zero, zero_add]
  cases P with
  | nil => simp [val]
  | cons r rs =>
    have he : m + 1 - (r :: rs).length + (r :: rs).length - 1 = m := by
      simp only [List.length_cons] at hm ⊢; omega
    rw [he]

lemma pos_of_fChart {m n : ℕ} {P Q : Poly} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hm : P.length ≤ m + 1) (hn : P.all (fun r => decide (r.length ≤ n + 1)) = true)
    (heq : eq (fChart m n P) Q = true) (hpp : pp Q = true) :
    0 < val (U_pq p q) (V_pq p q) P := by
  have hrows : ∀ r ∈ P, r.length ≤ n + 1 := fun r hr =>
    of_decide_eq_true (List.all_eq_true.mp hn r hr)
  have h1 := fChart_eval m n P hm hrows hp hq
  have h2 : 0 < val p q (fChart m n P) := by
    rw [verified _ _ heq]; exact pos Q hpp hp hq
  rw [h1] at h2
  exact pos_of_mul_pos_right h2 (mul_pos (pow_pos (uDen_pos hp) m) (pow_pos (vDen_pos hp hq) n)).le

/-! ### Fast Moebius transforms for the three covering boxes -/

-- Inner t / (1 + t)
def moeb01VGo (acc : Vec) (k : ℕ) : Vec → Vec
  | [] => acc
  | x::rs => moeb01VGo (add (0 :: acc) (if x == 0 then [] else rowMul1q k [x])) (k + 1) rs

lemma moeb01VGo_eval (acc r : Vec) (k : ℕ) {t : ℝ} (ht : 1 + t ≠ 0) :
    atR t (moeb01VGo acc k r) =
      t^r.length * atR t acc + (1 + t)^(k + r.length - 1) * atR (t / (1 + t)) r.reverse := by
  induction r generalizing acc k with
  | nil => simp [moeb01VGo, atR]
  | cons x rs ih =>
    rw [moeb01VGo, List.reverse_cons, atR_append_singleton, List.length_reverse,
      ih _ (k + 1), add_eval, atR, Int.cast_zero]
    have hx : atR t (if x == 0 then [] else rowMul1q k [x]) = (1 + t)^k * (x : ℝ) := by
      by_cases hz : x = 0
      · subst hz; simp [atR]
      · simp [hz, rowMul1q_eval, atR]
    rw [hx]
    have hT : t = (t / (1 + t)) * (1 + t) := by field_simp
    have h1 : k + 1 + rs.length - 1 = k + rs.length := by omega
    have h2 : k + (rs.length + 1) - 1 = k + rs.length := by omega
    have hTpow : t^rs.length = (t / (1 + t))^rs.length * (1 + t)^rs.length := by
      rw [← mul_pow, ← hT]
    rw [List.length_cons, h1, h2, pow_succ, pow_add]
    linear_combination (1 + t) ^ k * (x : ℝ) * hTpow

def moeb01V (n : ℕ) (r : Vec) : Vec := moeb01VGo [] (n + 1 - r.length) r.reverse

lemma moeb01V_eval (n : ℕ) (r : Vec) (hlen : r.length ≤ n + 1) {t : ℝ} (ht : 1 + t ≠ 0) :
    atR t (moeb01V n r) = (1 + t)^n * atR (t / (1 + t)) r := by
  unfold moeb01V
  rw [moeb01VGo_eval [] r.reverse (n + 1 - r.length) ht, List.length_reverse, List.reverse_reverse,
    show atR t [] = 0 from rfl, mul_zero, zero_add]
  cases r with
  | nil => simp [atR]
  | cons x rs =>
    have he : n + 1 - (x :: rs).length + (x :: rs).length - 1 = n := by
      simp only [List.length_cons] at hlen ⊢; omega
    rw [he]

def adjIn01 (n : ℕ) (P : Poly) : Poly := P.map (moeb01V n)

lemma adjIn01_eval (n : ℕ) (P : Poly) (hrows : ∀ r ∈ P, r.length ≤ n + 1)
    (s : ℝ) {t : ℝ} (ht : 1 + t ≠ 0) :
    val s t (adjIn01 n P) = (1 + t)^n * val s (t / (1 + t)) P := by
  induction P with
  | nil => simp [adjIn01, val]
  | cons r rs ih =>
    rw [adjIn01, List.map_cons, val, moeb01V_eval n r (hrows r (List.mem_cons_self ..)) ht,
      show rs.map (moeb01V n) = adjIn01 n rs from rfl,
      ih (fun r' h' => hrows r' (List.mem_cons_of_mem _ h')), val]
    ring

-- Inner 1 + t
def moeb1infVGo (acc : Vec) : Vec → Vec
  | [] => acc
  | x::rs => moeb1infVGo (add (mul1q acc) [x]) rs

lemma moeb1infVGo_eval (acc r : Vec) (t : ℝ) :
    atR t (moeb1infVGo acc r) = (1 + t)^r.length * atR t acc + atR (1 + t) r.reverse := by
  induction r generalizing acc with
  | nil => simp [moeb1infVGo, atR]
  | cons x rs ih =>
    rw [moeb1infVGo, List.reverse_cons, atR_append_singleton, List.length_reverse,
      ih, add_eval, mul1q_eval, show atR t [x] = (x : ℝ) from by simp [atR],
      List.length_cons, pow_succ']
    ring

def moeb1infV (r : Vec) : Vec := moeb1infVGo [] r.reverse

lemma moeb1infV_eval (r : Vec) (t : ℝ) : atR t (moeb1infV r) = atR (1 + t) r := by
  unfold moeb1infV
  rw [moeb1infVGo_eval [] r.reverse t, List.reverse_reverse, show atR t [] = 0 from rfl,
    mul_zero, zero_add]

def adjIn1inf (P : Poly) : Poly := P.map moeb1infV

lemma adjIn1inf_eval (P : Poly) (s t : ℝ) : val s t (adjIn1inf P) = val s (1 + t) P := by
  induction P with
  | nil => simp [adjIn1inf, val]
  | cons r rs ih =>
    rw [adjIn1inf, List.map_cons, val, moeb1infV_eval,
      show rs.map moeb1infV = adjIn1inf rs from rfl, ih, val]

-- Outer s / (1 + s)
def adjOut01Go (acc : Poly) (k : ℕ) : Poly → Poly
  | [] => acc
  | r::rs => adjOut01Go (plus (mulUN acc) (if r.isEmpty then [] else rowMulUD k [r])) (k + 1) rs

lemma adjOut01Go_eval (acc P : Poly) (k : ℕ) {s : ℝ} (t : ℝ) (hs : 1 + s ≠ 0) :
    val s t (adjOut01Go acc k P) =
      s^P.length * val s t acc + (1 + s)^(k + P.length - 1) * val (s / (1 + s)) t P.reverse := by
  induction P generalizing acc k with
  | nil => simp [adjOut01Go, val]
  | cons r rs ih =>
    rw [adjOut01Go, List.reverse_cons, val_append_singleton, List.length_reverse,
      ih _ (k + 1), plus_apply, mulUN_eval]
    have hr : val s t (if r.isEmpty then [] else rowMulUD k [r]) = (1 + s)^k * atR t r := by
      cases r with
      | nil => simp [val, atR]
      | cons a as => simp [rowMulUD_eval, val]
    rw [hr]
    have hS : s = (s / (1 + s)) * (1 + s) := by field_simp
    have h1 : k + 1 + rs.length - 1 = k + rs.length := by omega
    have h2 : k + (rs.length + 1) - 1 = k + rs.length := by omega
    have hSpow : s^rs.length = (s / (1 + s))^rs.length * (1 + s)^rs.length := by
      rw [← mul_pow, ← hS]
    rw [List.length_cons, h1, h2, pow_succ, pow_add]
    linear_combination (1 + s) ^ k * atR t r * hSpow

def adjOut01 (m : ℕ) (P : Poly) : Poly := adjOut01Go [] (m + 1 - P.length) P.reverse

lemma adjOut01_eval (m : ℕ) (P : Poly) (hm : P.length ≤ m + 1) {s : ℝ} (t : ℝ) (hs : 1 + s ≠ 0) :
    val s t (adjOut01 m P) = (1 + s)^m * val (s / (1 + s)) t P := by
  unfold adjOut01
  rw [adjOut01Go_eval [] P.reverse (m + 1 - P.length) t hs, List.length_reverse, List.reverse_reverse,
    show val s t [] = 0 from rfl, mul_zero, zero_add]
  cases P with
  | nil => simp [val]
  | cons r rs =>
    have he : m + 1 - (r :: rs).length + (r :: rs).length - 1 = m := by
      simp only [List.length_cons] at hm ⊢; omega
    rw [he]

-- Outer 1 + s
def adjOut1infGo (acc : Poly) : Poly → Poly
  | [] => acc
  | r::rs => adjOut1infGo (plus (mulUD acc) [r]) rs

lemma adjOut1infGo_eval (acc P : Poly) (s t : ℝ) :
    val s t (adjOut1infGo acc P) = (1 + s)^P.length * val s t acc + val (1 + s) t P.reverse := by
  induction P generalizing acc with
  | nil => simp [adjOut1infGo, val]
  | cons r rs ih =>
    rw [adjOut1infGo, List.reverse_cons, val_append_singleton, List.length_reverse,
      ih, plus_apply, mulUD_eval, show val s t [r] = atR t r from by simp [val],
      List.length_cons, pow_succ']
    ring

def adjOut1inf (P : Poly) : Poly := adjOut1infGo [] P.reverse

lemma adjOut1inf_eval (P : Poly) (s t : ℝ) : val s t (adjOut1inf P) = val (1 + s) t P := by
  unfold adjOut1inf
  rw [adjOut1infGo_eval [] P.reverse s t, List.reverse_reverse, show val s t [] = 0 from rfl,
    mul_zero, zero_add]

/-! ### Pentagon geometry and the 9 points in `(u, v)` coordinates -/

def R_uv (u v : ℝ) : ℝ := 1 + u + v - u * v
def H_uv (u v : ℝ) : ℝ := u * R_uv u v
def J_uv (u v : ℝ) : ℝ := v * R_uv u v
def f_uv (u v : ℝ) : ℝ := u + v^2 - u * v^2
def g_uv (u v : ℝ) : ℝ := v + u^2 - u^2 * v

def s0 (_ _ : ℝ) : E := xy 0 0
def s1 (u v : ℝ) : E := xy (R_uv u v) 0
def s2 (u v : ℝ) : E := xy (R_uv u v) (H_uv u v)
def s3 (u v : ℝ) : E := xy (J_uv u v) (R_uv u v)
def s4 (u v : ℝ) : E := xy 0 (R_uv u v)
def s5 (u v : ℝ) : E := xy (f_uv u v) (1 + 2 * v - 2 * u * v)
def s6 (u v : ℝ) : E := xy (f_uv u v) (g_uv u v)
def s7 (u v : ℝ) : E := xy (1 + 2 * u - 2 * u * v) 0
def s8 (u v : ℝ) : E := xy 0 (g_uv u v)

def pt (u v : ℝ) : Fin 9 → E :=
  ![s0 u v, s1 u v, s2 u v, s3 u v, s4 u v, s5 u v, s6 u v, s7 u v, s8 u v]

def common (u v : ℝ) : E := xy (R_uv u v + f_uv u v) (R_uv u v + g_uv u v)

lemma param_bounds {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < U_pq p q ∧ U_pq p q < 1 ∧ 0 < V_pq p q ∧ V_pq p q < U_pq p q ∧
      U_pq p q < V_pq p q * (1 + U_pq p q) := by
  have hdu := uDen_pos hp
  have hdv := vDen_pos hp hq
  refine ⟨div_pos hp hdu, ?_, div_pos (mul_pos hp (by linarith)) hdv, ?_, ?_⟩
  · rw [U_pq, div_lt_one hdu]; linarith
  · rw [U_pq, V_pq, div_lt_div_iff₀ hdv hdu]
    nlinarith only [hp, hq, mul_pos hp hq, mul_pos (mul_pos hp hp) hq]
  · rw [U_pq, V_pq]
    have h1 : 1 + p / (1 + p) = (1 + 2 * p) / (1 + p) := by field_simp; ring
    rw [h1, ← mul_div_mul_comm]
    rw [div_lt_div_iff₀ hdu (mul_pos hdv hdu)]
    have he : p * (1 + q) * (1 + 2 * p) * (1 + p) - p * ((1 + p + q + 2 * p * q) * (1 + p)) = p ^ 2 * (1 + p) := by ring
    linarith only [he, mul_pos (sq_pos_of_pos hp) hdu]

lemma param_inv {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ U_pq p q = u ∧ V_pq p q = v := by
  have hv : 0 < v := pos_of_mul_pos_left (hu.trans hband) (by linarith : (0 : ℝ) ≤ 1 + u)
  let p := u / (1 - u)
  let q := (u - v) / (v * (1 + u) - u)
  have hp : 0 < p := div_pos hu (sub_pos.mpr hu1)
  have hq : 0 < q := div_pos (sub_pos.mpr hvu) (sub_pos.mpr hband)
  refine ⟨p, q, hp, hq, ?_, ?_⟩
  · unfold U_pq p
    have h1 : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
    have h2 : 1 + u / (1 - u) ≠ 0 := (uDen_pos hp).ne'
    field_simp
    ring
  · unfold V_pq p q
    have h1 : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
    have h2 : v * (1 + u) - u ≠ 0 := (sub_pos.mpr hband).ne'
    have hu0 : u ≠ 0 := hu.ne'
    have h3 : 1 + u / (1 - u) + (u - v) / (v * (1 + u) - u) +
        2 * (u / (1 - u)) * ((u - v) / (v * (1 + u) - u)) ≠ 0 := (vDen_pos hp hq).ne'
    field_simp
    have hden' : (v * (1 + u) - u) * (1 - u + u) + (1 - u) * (u - v) + u * (u - v) * 2 = u ^ 2 := by ring
    rw [hden', div_eq_iff (pow_ne_zero 2 hu0)]
    ring

lemma R_pos {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) : 0 < R_uv u v := by
  unfold R_uv; nlinarith only [hu, hu1, hv, hv1]

lemma size_uv {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) :
    Skew.Size (R_uv u v) (H_uv u v) (J_uv u v) := by
  have hR := R_pos hu hu1 hv hv1
  refine ⟨mul_pos hu hR, mul_pos hv hR, ?_, ?_⟩
  · unfold H_uv; nlinarith only [hu1, hR]
  · unfold J_uv; nlinarith only [hv1, hR]

lemma mem_pt {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u)
    (i : Fin 9) : pt u v i ∈ Skew.beveled (R_uv u v) (H_uv u v) (J_uv u v) := by
  have hv : 0 < v := pos_of_mul_pos_left (hu.trans hband) (by linarith : (0 : ℝ) ≤ 1 + u)
  have hv1 : v < 1 := hvu.trans hu1
  have hS := size_uv hu hu1 hv hv1
  have hR := hS.r0
  have hk := hS.order.cycle
  fin_cases i
  · exact hk.mem
  · exact hk.next.mem
  · exact hk.next.next.mem
  · exact hk.next.next.next.mem
  · exact hk.next.next.next.next.mem
  · apply hS.mem <;> simp only [pt, s5, xy, f_uv, R_uv, H_uv, J_uv, Fin.isValue]
    · change 0 ≤ u + v ^ 2 - u * v ^ 2; nlinarith only [hu, hu1, hv, hv1, sq_nonneg v]
    · change 0 ≤ 1 + 2 * v - 2 * u * v; nlinarith only [hu, hu1, hv]
    · change u + v ^ 2 - u * v ^ 2 ≤ 1 + u + v - u * v; nlinarith only [hu, hu1, hv, hv1]
    · change 1 + 2 * v - 2 * u * v ≤ 1 + u + v - u * v; nlinarith only [hu, hu1, hv, hvu]
    · change 0 ≤ (1 + u + v - u * v) ^ 2 - (u * (1 + u + v - u * v)) * (v * (1 + u + v - u * v)) -
          ((1 + u + v - u * v) - u * (1 + u + v - u * v)) * (u + v ^ 2 - u * v ^ 2) -
          ((1 + u + v - u * v) - v * (1 + u + v - u * v)) * (1 + 2 * v - 2 * u * v)
      have he : (1 + u + v - u * v) ^ 2 - (u * (1 + u + v - u * v)) * (v * (1 + u + v - u * v)) -
          ((1 + u + v - u * v) - u * (1 + u + v - u * v)) * (u + v ^ 2 - u * v ^ 2) -
          ((1 + u + v - u * v) - v * (1 + u + v - u * v)) * (1 + 2 * v - 2 * u * v) =
          R_uv u v * (v ^ 2 * (1 - u) + u ^ 2 * (1 - v)) := by unfold R_uv; ring
      rw [he]
      exact mul_nonneg hR.le (add_nonneg (mul_nonneg (sq_nonneg v) (sub_pos.mpr hu1).le)
        (mul_nonneg (sq_nonneg u) (sub_pos.mpr hv1).le))
  · apply hS.mem <;> simp only [pt, s6, xy, f_uv, g_uv, R_uv, H_uv, J_uv, Fin.isValue]
    · change 0 ≤ u + v ^ 2 - u * v ^ 2; nlinarith only [hu, hu1, hv, hv1, sq_nonneg v]
    · change 0 ≤ v + u ^ 2 - u ^ 2 * v; nlinarith only [hu, hu1, hv, hv1, sq_nonneg u]
    · change u + v ^ 2 - u * v ^ 2 ≤ 1 + u + v - u * v; nlinarith only [hu, hu1, hv, hv1]
    · change v + u ^ 2 - u ^ 2 * v ≤ 1 + u + v - u * v; nlinarith only [hu, hu1, hv, hv1]
    · change 0 ≤ (1 + u + v - u * v) ^ 2 - (u * (1 + u + v - u * v)) * (v * (1 + u + v - u * v)) -
          ((1 + u + v - u * v) - u * (1 + u + v - u * v)) * (u + v ^ 2 - u * v ^ 2) -
          ((1 + u + v - u * v) - v * (1 + u + v - u * v)) * (v + u ^ 2 - u ^ 2 * v)
      have he : (1 + u + v - u * v) ^ 2 - (u * (1 + u + v - u * v)) * (v * (1 + u + v - u * v)) -
          ((1 + u + v - u * v) - u * (1 + u + v - u * v)) * (u + v ^ 2 - u * v ^ 2) -
          ((1 + u + v - u * v) - v * (1 + u + v - u * v)) * (v + u ^ 2 - u ^ 2 * v) =
          R_uv u v * ((1 - u * v) ^ 2 + u * v * (u * (1 - v) + v * (1 - u))) := by unfold R_uv; ring
      rw [he]
      have h1 := (sub_pos.mpr hu1).le
      have h2 := (sub_pos.mpr hv1).le
      exact mul_nonneg hR.le (add_nonneg (sq_nonneg _)
        (mul_nonneg (mul_nonneg hu.le hv.le) (add_nonneg (mul_nonneg hu.le h2) (mul_nonneg hv.le h1))))
  · apply hS.mem <;> simp only [pt, s7, xy, R_uv, H_uv, J_uv, Fin.isValue]
    · change 0 ≤ 1 + 2 * u - 2 * u * v; nlinarith only [hu, hv, hv1]
    · change (0 : ℝ) ≤ 0; exact le_rfl
    · change 1 + 2 * u - 2 * u * v ≤ 1 + u + v - u * v; nlinarith only [hband]
    · change (0 : ℝ) ≤ 1 + u + v - u * v; exact hR.le
    · change 0 ≤ (1 + u + v - u * v) ^ 2 - (u * (1 + u + v - u * v)) * (v * (1 + u + v - u * v)) -
          ((1 + u + v - u * v) - u * (1 + u + v - u * v)) * (1 + 2 * u - 2 * u * v) -
          ((1 + u + v - u * v) - v * (1 + u + v - u * v)) * 0
      have he : (1 + u + v - u * v) ^ 2 - (u * (1 + u + v - u * v)) * (v * (1 + u + v - u * v)) -
          ((1 + u + v - u * v) - u * (1 + u + v - u * v)) * (1 + 2 * u - 2 * u * v) -
          ((1 + u + v - u * v) - v * (1 + u + v - u * v)) * 0 =
          R_uv u v * (v * (1 - u * v) + u ^ 2 * (1 - v) * (2 - v)) := by unfold R_uv; ring
      rw [he]
      exact mul_nonneg hR.le (add_nonneg (mul_nonneg hv.le (by nlinarith only [hu, hu1, hv, hv1]))
        (mul_nonneg (mul_nonneg (sq_nonneg u) (sub_pos.mpr hv1).le) (by linarith only [hv1])))
  · apply hS.mem <;> simp only [pt, s8, xy, g_uv, R_uv, H_uv, J_uv, Fin.isValue]
    · change (0 : ℝ) ≤ 0; exact le_rfl
    · change 0 ≤ v + u ^ 2 - u ^ 2 * v; nlinarith only [hu, hu1, hv, hv1, sq_nonneg u]
    · change (0 : ℝ) ≤ 1 + u + v - u * v; exact hR.le
    · change v + u ^ 2 - u ^ 2 * v ≤ 1 + u + v - u * v; nlinarith only [hu, hu1, hv, hv1]
    · change 0 ≤ (1 + u + v - u * v) ^ 2 - (u * (1 + u + v - u * v)) * (v * (1 + u + v - u * v)) -
          ((1 + u + v - u * v) - u * (1 + u + v - u * v)) * 0 -
          ((1 + u + v - u * v) - v * (1 + u + v - u * v)) * (v + u ^ 2 - u ^ 2 * v)
      have he : (1 + u + v - u * v) ^ 2 - (u * (1 + u + v - u * v)) * (v * (1 + u + v - u * v)) -
          ((1 + u + v - u * v) - u * (1 + u + v - u * v)) * 0 -
          ((1 + u + v - u * v) - v * (1 + u + v - u * v)) * (v + u ^ 2 - u ^ 2 * v) =
          R_uv u v * ((1 - u * v) ^ 2 + u * (1 - u) + v ^ 2 * (1 - u) + u ^ 2 * v * (1 - v)) := by
        unfold R_uv; ring
      rw [he]
      have h1 := (sub_pos.mpr hu1).le
      have h2 := (sub_pos.mpr hv1).le
      exact mul_nonneg hR.le (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
        (mul_nonneg hu.le h1)) (mul_nonneg (sq_nonneg v) h1))
        (mul_nonneg (mul_nonneg (sq_nonneg u) hv.le) h2))

lemma sum_X (u v : ℝ) : ∑ i : Fin 3, ![pt u v 0, pt u v 2, pt u v 5] i = common u v := by
  rw [Fin.sum_univ_three]
  ext i; fin_cases i
  · change 0 + R_uv u v + f_uv u v = R_uv u v + f_uv u v; ring
  · change 0 + H_uv u v + (1 + 2 * v - 2 * u * v) = R_uv u v + g_uv u v
    simp only [H_uv, g_uv, R_uv]; ring

lemma sum_Y (u v : ℝ) : ∑ i : Fin 3, ![pt u v 1, pt u v 4, pt u v 6] i = common u v := by
  rw [Fin.sum_univ_three]
  ext i; fin_cases i
  · change R_uv u v + 0 + f_uv u v = R_uv u v + f_uv u v; ring
  · change 0 + R_uv u v + g_uv u v = R_uv u v + g_uv u v; ring

lemma sum_Z (u v : ℝ) : ∑ i : Fin 3, ![pt u v 3, pt u v 7, pt u v 8] i = common u v := by
  rw [Fin.sum_univ_three]
  ext i; fin_cases i
  · change J_uv u v + (1 + 2 * u - 2 * u * v) + 0 = R_uv u v + f_uv u v
    simp only [J_uv, f_uv, R_uv]; ring
  · change R_uv u v + 0 + g_uv u v = R_uv u v + g_uv u v; ring

lemma slice_X {u v : ℝ} (hu : 0 < u) (hu1 : u < 1) (hband : u < v * (1 + u)) (hvu : v < u) :
    ![pt u v 0, pt u v 2, pt u v 5] ∈ Dual.slice 3 (Skew.beveled (R_uv u v) (H_uv u v) (J_uv u v)) (common u v) := by
  refine ⟨fun i => ?_, sum_X u v⟩
  fin_cases i
  · exact mem_pt hu hu1 hband hvu 0
  · exact mem_pt hu hu1 hband hvu 2
  · exact mem_pt hu hu1 hband hvu 5

/-! ### PathLaw lifting that kills vertex 0 and collinear segments (0,7,1), (0,8,4) -/

def liftF (F : E → E → ℝ) (o : E) (a b : E) : ℝ := F a b + F b o + F o a

lemma liftF_rev {F : E → E → ℝ} (hF : PathLaw F) (o a b : E) :
    liftF F o b a = -liftF F o a b := by
  unfold liftF; linarith only [hF.1 a b, hF.1 a o, hF.1 b o]

lemma liftF_zero_l {F : E → E → ℝ} (hF : PathLaw F) (o a : E) : liftF F o o a = 0 := by
  unfold liftF; linarith only [hF.1 o a, hF.1 o o]

lemma liftF_zero_r {F : E → E → ℝ} (hF : PathLaw F) (o a : E) : liftF F o a o = 0 := by
  unfold liftF; linarith only [hF.1 o a, hF.1 o o]

lemma liftF_circ {F : E → E → ℝ} (hF : PathLaw F) (o a b c : E) :
    circulation (liftF F o) a b c = circulation F a b c := by
  unfold circulation liftF; linarith only [hF.1 a o, hF.1 b o, hF.1 c o]

lemma liftF_bound {F : E → E → ℝ} (hF : PathLaw F) (a b c d e : E) :
    boundary (liftF F a) a b c d e = liftF F a b c + liftF F a c d + liftF F a d e := by
  unfold boundary; linarith only [liftF_zero_l hF a b, liftF_zero_r hF a e]

lemma liftF_bound_eq {F : E → E → ℝ} (hF : PathLaw F) (a b c d e : E) :
    boundary (liftF F a) a b c d e = boundary F a b c d e := by
  rw [liftF_bound hF]; unfold liftF boundary
  linarith only [hF.1 a b, hF.1 a c, hF.1 a d, hF.1 a e]

lemma liftF_17 {F : E → E → ℝ} (hF : PathLaw F) (u v : ℝ) :
    liftF F (pt u v 0) (pt u v 1) (pt u v 7) = 0 := by
  have hd : det (pt u v 1) (pt u v 7) (pt u v 0) = 0 := by simp [det, pt, s0, s1, s7, xy]
  have hf := hF.flat hd; unfold liftF; linarith only [hf]

lemma liftF_48 {F : E → E → ℝ} (hF : PathLaw F) (u v : ℝ) :
    liftF F (pt u v 0) (pt u v 4) (pt u v 8) = 0 := by
  have hd : det (pt u v 4) (pt u v 8) (pt u v 0) = 0 := by simp [det, pt, s0, s4, s8, xy]
  have hf := hF.flat hd; unfold liftF; linarith only [hf]

/-! ### Scaling and coordinate swap for `n = 3` -/

lemma shrink3 {R P Q : ℝ} (h : Skew.Size R P Q)
    (ht : Published (Skew.beveled R P Q) 3) : Published (Skew.beveled 1 (P/R) (Q/R)) 3 := by
  have hd : det 0 (xy R⁻¹ 0) (xy 0 R⁻¹) ≠ 0 := by simp [det, xy, h.r0.ne']
  have hv (x y : ℝ) : frame 0 (xy R⁻¹ 0) (xy 0 R⁻¹) (xy x y) = xy (x*R⁻¹) (y*R⁻¹) := by
    rw [frame_xy]; ext j; fin_cases j <;> simp [xy]
  have hi := push ht hd 0
  unfold Skew.beveled O B C D E₀ at hi ⊢
  rw [frame_hull5] at hi
  simp only [hv, zero_mul, mul_inv_cancel₀ h.r0.ne'] at hi
  simpa only [div_eq_mul_inv] using hi

lemma exchange3 {P Q : ℝ} (h : Published (Skew.beveled 1 P Q) 3) :
    Published (Skew.beveled 1 Q P) 3 := by
  have hd : det 0 (xy 0 1) (xy 1 0) ≠ 0 := by norm_num [det, xy]
  have hv (x y : ℝ) : frame 0 (xy 0 1) (xy 1 0) (xy x y) = xy y x := by
    rw [frame_xy]; ext j; fin_cases j <;> simp [xy]
  have hi := push h hd 0
  unfold Skew.beveled O B C D E₀ at hi ⊢
  rw [frame_hull5] at hi
  simp only [hv] at hi
  have he : hull5 (xy 0 0) (xy 0 1) (xy P 1) (xy 1 Q) (xy 1 0) =
      hull5 (xy 0 0) (xy 1 0) (xy 1 Q) (xy P 1) (xy 0 1) := by
    unfold hull5; congr 1; ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  rwa [he] at hi

lemma ratio_eq_circ (F : E → E → ℝ) (a b c : E) :
    ratio F a b c = circulation F a b c / det a b c := by
  unfold ratio circulation; ring

/-! ### Exact determinant polynomials and strict signs for all 24 triangles -/

def dp_t013 : Poly := [[1,2,1],[2,0,-2],[1,-2,1]]
def dq_t013 : Poly := [[1,2,1],[8,18,10],[20,52,33],[16,52,40],[4,16,16]]
def dp_t018 : Poly := [[0,1,1],[0,1,-1],[1,0,-1],[1,-2,1]]
def dq_t018 : Poly := [[],[1,2,1],[7,15,8],[15,36,21],[10,31,22],[2,8,8]]
def dp_t043 : Poly := [[0,1,2,1],[0,2,0,-2],[0,1,-2,1]]
def dq_t043 : Poly := [[],[1,3,3,1],[8,26,28,10],[20,72,85,33],[16,68,92,40],[4,20,32,16]]
def dp_t047 : Poly := [[1,1],[3,-1,-2],[2,-4,2]]
def dq_t047 : Poly := [[1,2,1],[8,18,10],[19,51,33],[12,47,40],[2,12,16]]
def dp_t067 : Poly := [[0,1],[0,2,-2],[1,-1],[2,-4,2]]
def dq_t067 : Poly := [[],[1,2,1],[7,15,8],[14,35,21],[7,28,22],[1,6,8]]
def dp_t068 : Poly := [[0,0,0,1],[0,1,0,-1],[0,0,1,-1],[1,-1,-1,1]]
def dq_t068 : Poly := [[],[],[1,3,3,1],[6,20,22,8],[11,42,52,21],[6,29,45,22],[1,6,12,8]]
def dp_t213 : Poly := [[],[1,1,-1,-1],[2,-2,-2,2],[1,-3,3,-1]]
def dq_t213 : Poly := [[],[1,3,3,1],[8,27,30,11],[20,80,103,43],[16,88,144,73],[4,36,84,56],[0,4,16,16]]
def dp_t217 : Poly := [[],[0,1,1],[-1,1],[-1,2,-1]]
def dq_t217 : Poly := [[],[],[],[1,1],[4,5],[2,4]]
def dp_t218 : Poly := [[],[1,2,1],[2,0,-2],[1,-2,1]]
def dq_t218 : Poly := [[],[1,2,1],[8,18,10],[20,52,33],[16,52,40],[4,16,16]]
def dp_t243 : Poly := [[0,1,2,1],[0,1,-2,-3],[0,-1,-2,3],[0,-1,2,-1]]
def dq_t243 : Poly := [[],[1,3,3,1],[8,26,28,10],[20,72,85,33],[16,68,92,40],[4,20,32,16]]
def dp_t247 : Poly := [[0,1,1],[0,2],[2,1,-3],[2,-4,2]]
def dq_t247 : Poly := [[],[1,2,1],[9,19,10],[24,57,33],[18,56,40],[4,16,16]]
def dp_t248 : Poly := [[1,1],[2,-1,-1],[0,-2,2],[-1,2,-1]]
def dq_t248 : Poly := [[1,2,1],[8,18,10],[21,55,35],[21,68,52],[10,37,34],[2,8,8]]
def dp_t263 : Poly := [[1,1],[1,-3,-1,1],[0,-1,3,-2],[0,1,-2,1]]
def dq_t263 : Poly := [[1,3,3,1],[8,27,30,11],[22,86,109,45],[26,122,182,87],[16,87,153,86],[4,28,61,42],[0,2,8,8]]
def dp_t267 : Poly := [[0,0,1],[1,0,0,-1],[2,-1,-3,2],[0,-1,2,-1]]
def dq_t267 : Poly := [[],[1,3,3,1],[8,27,30,11],[21,82,104,43],[20,97,149,73],[8,48,92,56],[1,8,20,16]]
def dp_t268 : Poly := [[0,0,0,-1],[0,-1,1,2],[1,1,-1,-1]]
def dq_t268 : Poly := [[],[],[],[1,4,5,2],[3,14,21,10],[1,6,12,8]]
def dp_t513 : Poly := [[0,0,1,1],[0,1,1,-2],[0,1,-2,1]]
def dq_t513 : Poly := [[],[],[2,6,6,2],[9,30,33,12],[8,33,43,18],[2,10,16,8]]
def dp_t517 : Poly := [[0,1,2],[-1,-1],[0,2,-2]]
def dq_t517 : Poly := [[],[],[1,1],[4,5],[1,2]]
def dp_t518 : Poly := [[1,2,1,1],[1,-1,-3,-1],[-1,-2,4,-1],[0,1,-2,1]]
def dq_t518 : Poly := [[1,3,3,1],[9,30,33,12],[29,109,134,54],[42,180,251,114],[31,146,228,117],[10,53,93,54],[1,6,12,8]]
def dp_t543 : Poly := [[0,0,-1,-1],[0,1,1,2],[0,1,0,-1]]
def dq_t543 : Poly := [[],[],[],[1,4,5,2],[4,17,23,10],[2,10,16,8]]
def dp_t547 : Poly := [[0,1,1,1],[0,2,-2,-2],[-1,-1,1,1]]
def dq_t547 : Poly := [[],[1,3,3,1],[6,20,22,8],[10,38,47,19],[5,21,28,12],[1,4,4]]
def dp_t548 : Poly := [[0,0,1],[1,0,0,-1],[1,-1,-2,2],[-1,1,1,-1]]
def dq_t548 : Poly := [[],[1,3,3,1],[7,24,27,10],[16,64,83,35],[14,67,104,52],[6,32,57,34],[1,6,12,8]]
def dp_t563 : Poly := [[0,1,1],[-1,0,-1],[0,1,-1],[1,-2,1]]
def dq_t563 : Poly := [[],[],[1,1],[4,5],[2,4]]
def dp_t567 : Poly := [[1,1,-1,-1],[1,-3,-1,3],[-1,-1,5,-3],[-1,3,-3,1]]
def dq_t567 : Poly := [[1,3,3,1],[8,27,30,11],[20,80,103,43],[16,88,144,73],[4,36,84,56],[0,4,16,16]]
def dp_t568 : Poly := [[0,0,1,1],[1,1,-1,-3],[0,-2,-1,3],[-1,1,1,-1]]
def dq_t568 : Poly := [[],[1,3,3,1],[7,24,27,10],[15,60,78,33],[10,49,78,40],[2,12,24,16]]

lemma det_eq_t013 (u v : ℝ) : (1 : ℝ) * det (pt u v 0) (pt u v 1) (pt u v 3) = val u v dp_t013 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t013, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t013 : eq (fChart 2 2 dp_t013) dq_t013 = true := by decide +kernel
lemma pp_dq_t013 : pp dq_t013 = true := by decide +kernel

lemma det_pos_t013 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 0) (pt (U_pq p q) (V_pq p q) 1) (pt (U_pq p q) (V_pq p q) 3) := by
  rw [det_eq_t013]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t013 pp_dq_t013

lemma det_ne_t013 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 0) (pt (U_pq p q) (V_pq p q) 1) (pt (U_pq p q) (V_pq p q) 3) ≠ 0 := by
  have h := det_pos_t013 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t018 (u v : ℝ) : (1 : ℝ) * det (pt u v 0) (pt u v 1) (pt u v 8) = val u v dp_t018 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t018, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t018 : eq (fChart 3 2 dp_t018) dq_t018 = true := by decide +kernel
lemma pp_dq_t018 : pp dq_t018 = true := by decide +kernel

lemma det_pos_t018 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 0) (pt (U_pq p q) (V_pq p q) 1) (pt (U_pq p q) (V_pq p q) 8) := by
  rw [det_eq_t018]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t018 pp_dq_t018

lemma det_ne_t018 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 0) (pt (U_pq p q) (V_pq p q) 1) (pt (U_pq p q) (V_pq p q) 8) ≠ 0 := by
  have h := det_pos_t018 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t043 (u v : ℝ) : (-1 : ℝ) * det (pt u v 0) (pt u v 4) (pt u v 3) = val u v dp_t043 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t043, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t043 : eq (fChart 2 3 dp_t043) dq_t043 = true := by decide +kernel
lemma pp_dq_t043 : pp dq_t043 = true := by decide +kernel

lemma det_pos_t043 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (-1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 0) (pt (U_pq p q) (V_pq p q) 4) (pt (U_pq p q) (V_pq p q) 3) := by
  rw [det_eq_t043]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t043 pp_dq_t043

lemma det_ne_t043 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 0) (pt (U_pq p q) (V_pq p q) 4) (pt (U_pq p q) (V_pq p q) 3) ≠ 0 := by
  have h := det_pos_t043 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t047 (u v : ℝ) : (-1 : ℝ) * det (pt u v 0) (pt u v 4) (pt u v 7) = val u v dp_t047 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t047, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t047 : eq (fChart 2 2 dp_t047) dq_t047 = true := by decide +kernel
lemma pp_dq_t047 : pp dq_t047 = true := by decide +kernel

lemma det_pos_t047 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (-1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 0) (pt (U_pq p q) (V_pq p q) 4) (pt (U_pq p q) (V_pq p q) 7) := by
  rw [det_eq_t047]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t047 pp_dq_t047

lemma det_ne_t047 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 0) (pt (U_pq p q) (V_pq p q) 4) (pt (U_pq p q) (V_pq p q) 7) ≠ 0 := by
  have h := det_pos_t047 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t067 (u v : ℝ) : (-1 : ℝ) * det (pt u v 0) (pt u v 6) (pt u v 7) = val u v dp_t067 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t067, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t067 : eq (fChart 3 2 dp_t067) dq_t067 = true := by decide +kernel
lemma pp_dq_t067 : pp dq_t067 = true := by decide +kernel

lemma det_pos_t067 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (-1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 0) (pt (U_pq p q) (V_pq p q) 6) (pt (U_pq p q) (V_pq p q) 7) := by
  rw [det_eq_t067]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t067 pp_dq_t067

lemma det_ne_t067 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 0) (pt (U_pq p q) (V_pq p q) 6) (pt (U_pq p q) (V_pq p q) 7) ≠ 0 := by
  have h := det_pos_t067 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t068 (u v : ℝ) : (1 : ℝ) * det (pt u v 0) (pt u v 6) (pt u v 8) = val u v dp_t068 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t068, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t068 : eq (fChart 3 3 dp_t068) dq_t068 = true := by decide +kernel
lemma pp_dq_t068 : pp dq_t068 = true := by decide +kernel

lemma det_pos_t068 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 0) (pt (U_pq p q) (V_pq p q) 6) (pt (U_pq p q) (V_pq p q) 8) := by
  rw [det_eq_t068]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t068 pp_dq_t068

lemma det_ne_t068 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 0) (pt (U_pq p q) (V_pq p q) 6) (pt (U_pq p q) (V_pq p q) 8) ≠ 0 := by
  have h := det_pos_t068 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t213 (u v : ℝ) : (-1 : ℝ) * det (pt u v 2) (pt u v 1) (pt u v 3) = val u v dp_t213 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t213, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t213 : eq (fChart 3 3 dp_t213) dq_t213 = true := by decide +kernel
lemma pp_dq_t213 : pp dq_t213 = true := by decide +kernel

lemma det_pos_t213 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (-1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 2) (pt (U_pq p q) (V_pq p q) 1) (pt (U_pq p q) (V_pq p q) 3) := by
  rw [det_eq_t213]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t213 pp_dq_t213

lemma det_ne_t213 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 2) (pt (U_pq p q) (V_pq p q) 1) (pt (U_pq p q) (V_pq p q) 3) ≠ 0 := by
  have h := det_pos_t213 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t217 (u v : ℝ) : (-1 : ℝ) * det (pt u v 2) (pt u v 1) (pt u v 7) = val u v dp_t217 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t217, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t217 : eq (fChart 3 2 dp_t217) dq_t217 = true := by decide +kernel
lemma pp_dq_t217 : pp dq_t217 = true := by decide +kernel

lemma det_pos_t217 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (-1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 2) (pt (U_pq p q) (V_pq p q) 1) (pt (U_pq p q) (V_pq p q) 7) := by
  rw [det_eq_t217]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t217 pp_dq_t217

lemma det_ne_t217 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 2) (pt (U_pq p q) (V_pq p q) 1) (pt (U_pq p q) (V_pq p q) 7) ≠ 0 := by
  have h := det_pos_t217 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t218 (u v : ℝ) : (-1 : ℝ) * det (pt u v 2) (pt u v 1) (pt u v 8) = val u v dp_t218 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t218, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t218 : eq (fChart 3 2 dp_t218) dq_t218 = true := by decide +kernel
lemma pp_dq_t218 : pp dq_t218 = true := by decide +kernel

lemma det_pos_t218 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (-1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 2) (pt (U_pq p q) (V_pq p q) 1) (pt (U_pq p q) (V_pq p q) 8) := by
  rw [det_eq_t218]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t218 pp_dq_t218

lemma det_ne_t218 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 2) (pt (U_pq p q) (V_pq p q) 1) (pt (U_pq p q) (V_pq p q) 8) ≠ 0 := by
  have h := det_pos_t218 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t243 (u v : ℝ) : (-1 : ℝ) * det (pt u v 2) (pt u v 4) (pt u v 3) = val u v dp_t243 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t243, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t243 : eq (fChart 3 3 dp_t243) dq_t243 = true := by decide +kernel
lemma pp_dq_t243 : pp dq_t243 = true := by decide +kernel

lemma det_pos_t243 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (-1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 2) (pt (U_pq p q) (V_pq p q) 4) (pt (U_pq p q) (V_pq p q) 3) := by
  rw [det_eq_t243]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t243 pp_dq_t243

lemma det_ne_t243 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 2) (pt (U_pq p q) (V_pq p q) 4) (pt (U_pq p q) (V_pq p q) 3) ≠ 0 := by
  have h := det_pos_t243 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t247 (u v : ℝ) : (1 : ℝ) * det (pt u v 2) (pt u v 4) (pt u v 7) = val u v dp_t247 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t247, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t247 : eq (fChart 3 2 dp_t247) dq_t247 = true := by decide +kernel
lemma pp_dq_t247 : pp dq_t247 = true := by decide +kernel

lemma det_pos_t247 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 2) (pt (U_pq p q) (V_pq p q) 4) (pt (U_pq p q) (V_pq p q) 7) := by
  rw [det_eq_t247]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t247 pp_dq_t247

lemma det_ne_t247 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 2) (pt (U_pq p q) (V_pq p q) 4) (pt (U_pq p q) (V_pq p q) 7) ≠ 0 := by
  have h := det_pos_t247 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t248 (u v : ℝ) : (1 : ℝ) * det (pt u v 2) (pt u v 4) (pt u v 8) = val u v dp_t248 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t248, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t248 : eq (fChart 3 2 dp_t248) dq_t248 = true := by decide +kernel
lemma pp_dq_t248 : pp dq_t248 = true := by decide +kernel

lemma det_pos_t248 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 2) (pt (U_pq p q) (V_pq p q) 4) (pt (U_pq p q) (V_pq p q) 8) := by
  rw [det_eq_t248]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t248 pp_dq_t248

lemma det_ne_t248 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 2) (pt (U_pq p q) (V_pq p q) 4) (pt (U_pq p q) (V_pq p q) 8) ≠ 0 := by
  have h := det_pos_t248 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t263 (u v : ℝ) : (-1 : ℝ) * det (pt u v 2) (pt u v 6) (pt u v 3) = val u v dp_t263 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t263, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t263 : eq (fChart 3 3 dp_t263) dq_t263 = true := by decide +kernel
lemma pp_dq_t263 : pp dq_t263 = true := by decide +kernel

lemma det_pos_t263 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (-1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 2) (pt (U_pq p q) (V_pq p q) 6) (pt (U_pq p q) (V_pq p q) 3) := by
  rw [det_eq_t263]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t263 pp_dq_t263

lemma det_ne_t263 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 2) (pt (U_pq p q) (V_pq p q) 6) (pt (U_pq p q) (V_pq p q) 3) ≠ 0 := by
  have h := det_pos_t263 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t267 (u v : ℝ) : (1 : ℝ) * det (pt u v 2) (pt u v 6) (pt u v 7) = val u v dp_t267 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t267, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t267 : eq (fChart 3 3 dp_t267) dq_t267 = true := by decide +kernel
lemma pp_dq_t267 : pp dq_t267 = true := by decide +kernel

lemma det_pos_t267 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 2) (pt (U_pq p q) (V_pq p q) 6) (pt (U_pq p q) (V_pq p q) 7) := by
  rw [det_eq_t267]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t267 pp_dq_t267

lemma det_ne_t267 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 2) (pt (U_pq p q) (V_pq p q) 6) (pt (U_pq p q) (V_pq p q) 7) ≠ 0 := by
  have h := det_pos_t267 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t268 (u v : ℝ) : (-1 : ℝ) * det (pt u v 2) (pt u v 6) (pt u v 8) = val u v dp_t268 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t268, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t268 : eq (fChart 2 3 dp_t268) dq_t268 = true := by decide +kernel
lemma pp_dq_t268 : pp dq_t268 = true := by decide +kernel

lemma det_pos_t268 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (-1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 2) (pt (U_pq p q) (V_pq p q) 6) (pt (U_pq p q) (V_pq p q) 8) := by
  rw [det_eq_t268]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t268 pp_dq_t268

lemma det_ne_t268 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 2) (pt (U_pq p q) (V_pq p q) 6) (pt (U_pq p q) (V_pq p q) 8) ≠ 0 := by
  have h := det_pos_t268 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t513 (u v : ℝ) : (1 : ℝ) * det (pt u v 5) (pt u v 1) (pt u v 3) = val u v dp_t513 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t513, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t513 : eq (fChart 2 3 dp_t513) dq_t513 = true := by decide +kernel
lemma pp_dq_t513 : pp dq_t513 = true := by decide +kernel

lemma det_pos_t513 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 5) (pt (U_pq p q) (V_pq p q) 1) (pt (U_pq p q) (V_pq p q) 3) := by
  rw [det_eq_t513]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t513 pp_dq_t513

lemma det_ne_t513 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 5) (pt (U_pq p q) (V_pq p q) 1) (pt (U_pq p q) (V_pq p q) 3) ≠ 0 := by
  have h := det_pos_t513 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t517 (u v : ℝ) : (-1 : ℝ) * det (pt u v 5) (pt u v 1) (pt u v 7) = val u v dp_t517 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t517, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t517 : eq (fChart 2 2 dp_t517) dq_t517 = true := by decide +kernel
lemma pp_dq_t517 : pp dq_t517 = true := by decide +kernel

lemma det_pos_t517 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (-1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 5) (pt (U_pq p q) (V_pq p q) 1) (pt (U_pq p q) (V_pq p q) 7) := by
  rw [det_eq_t517]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t517 pp_dq_t517

lemma det_ne_t517 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 5) (pt (U_pq p q) (V_pq p q) 1) (pt (U_pq p q) (V_pq p q) 7) ≠ 0 := by
  have h := det_pos_t517 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t518 (u v : ℝ) : (-1 : ℝ) * det (pt u v 5) (pt u v 1) (pt u v 8) = val u v dp_t518 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t518, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t518 : eq (fChart 3 3 dp_t518) dq_t518 = true := by decide +kernel
lemma pp_dq_t518 : pp dq_t518 = true := by decide +kernel

lemma det_pos_t518 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (-1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 5) (pt (U_pq p q) (V_pq p q) 1) (pt (U_pq p q) (V_pq p q) 8) := by
  rw [det_eq_t518]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t518 pp_dq_t518

lemma det_ne_t518 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 5) (pt (U_pq p q) (V_pq p q) 1) (pt (U_pq p q) (V_pq p q) 8) ≠ 0 := by
  have h := det_pos_t518 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t543 (u v : ℝ) : (-1 : ℝ) * det (pt u v 5) (pt u v 4) (pt u v 3) = val u v dp_t543 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t543, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t543 : eq (fChart 2 3 dp_t543) dq_t543 = true := by decide +kernel
lemma pp_dq_t543 : pp dq_t543 = true := by decide +kernel

lemma det_pos_t543 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (-1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 5) (pt (U_pq p q) (V_pq p q) 4) (pt (U_pq p q) (V_pq p q) 3) := by
  rw [det_eq_t543]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t543 pp_dq_t543

lemma det_ne_t543 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 5) (pt (U_pq p q) (V_pq p q) 4) (pt (U_pq p q) (V_pq p q) 3) ≠ 0 := by
  have h := det_pos_t543 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t547 (u v : ℝ) : (1 : ℝ) * det (pt u v 5) (pt u v 4) (pt u v 7) = val u v dp_t547 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t547, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t547 : eq (fChart 2 3 dp_t547) dq_t547 = true := by decide +kernel
lemma pp_dq_t547 : pp dq_t547 = true := by decide +kernel

lemma det_pos_t547 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 5) (pt (U_pq p q) (V_pq p q) 4) (pt (U_pq p q) (V_pq p q) 7) := by
  rw [det_eq_t547]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t547 pp_dq_t547

lemma det_ne_t547 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 5) (pt (U_pq p q) (V_pq p q) 4) (pt (U_pq p q) (V_pq p q) 7) ≠ 0 := by
  have h := det_pos_t547 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t548 (u v : ℝ) : (1 : ℝ) * det (pt u v 5) (pt u v 4) (pt u v 8) = val u v dp_t548 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t548, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t548 : eq (fChart 3 3 dp_t548) dq_t548 = true := by decide +kernel
lemma pp_dq_t548 : pp dq_t548 = true := by decide +kernel

lemma det_pos_t548 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 5) (pt (U_pq p q) (V_pq p q) 4) (pt (U_pq p q) (V_pq p q) 8) := by
  rw [det_eq_t548]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t548 pp_dq_t548

lemma det_ne_t548 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 5) (pt (U_pq p q) (V_pq p q) 4) (pt (U_pq p q) (V_pq p q) 8) ≠ 0 := by
  have h := det_pos_t548 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t563 (u v : ℝ) : (1 : ℝ) * det (pt u v 5) (pt u v 6) (pt u v 3) = val u v dp_t563 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t563, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t563 : eq (fChart 3 2 dp_t563) dq_t563 = true := by decide +kernel
lemma pp_dq_t563 : pp dq_t563 = true := by decide +kernel

lemma det_pos_t563 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 5) (pt (U_pq p q) (V_pq p q) 6) (pt (U_pq p q) (V_pq p q) 3) := by
  rw [det_eq_t563]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t563 pp_dq_t563

lemma det_ne_t563 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 5) (pt (U_pq p q) (V_pq p q) 6) (pt (U_pq p q) (V_pq p q) 3) ≠ 0 := by
  have h := det_pos_t563 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t567 (u v : ℝ) : (1 : ℝ) * det (pt u v 5) (pt u v 6) (pt u v 7) = val u v dp_t567 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t567, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t567 : eq (fChart 3 3 dp_t567) dq_t567 = true := by decide +kernel
lemma pp_dq_t567 : pp dq_t567 = true := by decide +kernel

lemma det_pos_t567 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 5) (pt (U_pq p q) (V_pq p q) 6) (pt (U_pq p q) (V_pq p q) 7) := by
  rw [det_eq_t567]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t567 pp_dq_t567

lemma det_ne_t567 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 5) (pt (U_pq p q) (V_pq p q) 6) (pt (U_pq p q) (V_pq p q) 7) ≠ 0 := by
  have h := det_pos_t567 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


lemma det_eq_t568 (u v : ℝ) : (-1 : ℝ) * det (pt u v 5) (pt u v 6) (pt u v 8) = val u v dp_t568 := by
  simp only [det, pt, s0, s1, s2, s3, s4, s5, s6, s7, s8, R_uv, H_uv, J_uv, f_uv, g_uv, xy,
    dp_t568, val, atR, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

lemma chart_dp_t568 : eq (fChart 3 3 dp_t568) dq_t568 = true := by decide +kernel
lemma pp_dq_t568 : pp dq_t568 = true := by decide +kernel

lemma det_pos_t568 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < (-1 : ℝ) * det (pt (U_pq p q) (V_pq p q) 5) (pt (U_pq p q) (V_pq p q) 6) (pt (U_pq p q) (V_pq p q) 8) := by
  rw [det_eq_t568]
  exact pos_of_fChart hp hq (by decide +kernel) (by decide +kernel) chart_dp_t568 pp_dq_t568

lemma det_ne_t568 {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    det (pt (U_pq p q) (V_pq p q) 5) (pt (U_pq p q) (V_pq p q) 6) (pt (U_pq p q) (V_pq p q) 8) ≠ 0 := by
  have h := det_pos_t568 hp hq
  intro hz; rw [hz, mul_zero] at h; exact lt_irrefl 0 h


end PentMix.Table.Param.Skew3
