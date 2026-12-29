import OpenFamily

/- Effective local stability, in the original coordinate frame. -/
noncomputable section
namespace PentMix.Table.Local
open Five.Sample
variable {x y z t u v : ℝ} {a b c a' b' c' : E}

def Near (a b : E) (r : ℝ) : Prop := ∀ i, |a i-b i| ≤ r
def Small (a : E) : Prop := ∀ i, |a i| ≤ 4
def Tight (p : Verts) : Prop := ∀ j, Near (p j) (point j) (1/10^10)
def Close (P Q : Nodes) := ∀ i, Near (P i) (Q i) (1/10^7) ∧ Small (Q i)

lemma diffBound (h : |x-y| ≤ t) (k : |u-v| ≤ t) : |(x-u)-(y-v)| ≤ 2*t := by
  rw [show x-u-(y-v) = x-y-(u-v) by ring]
  linarith only [abs_sub (x-y) (u-v),h,k]

lemma productBound {a b a' b' : ℝ} (h : |a-a'| ≤ 2*t) (k : |b-b'| ≤ 2*t)
    (ha : |a'| ≤ 8) (hb : |b'| ≤ 8) (ht : t ≤ 1) :
    |a*b-a'*b'| ≤ 36*t := by
  have h₁ : |b| ≤ 10 := by linarith only [k,hb,ht,abs_sub_abs_le_abs_sub b b']
  rw [show a*b-a'*b'=(a-a')*b+a'*(b-b') by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul h h₁ (abs_nonneg b) ((abs_nonneg _).trans h),
    mul_le_mul ha k (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 8)]

lemma det_error (ha : Near a a' t) (hb : Near b b' t) (hc : Near c c' t)
    (hu : Small a') (hv : Small b') (hw : Small c') (ht : t ≤ 1) :
    |det a b c - det a' b' c'| ≤ 72*t := by
  have hx (i) : |b' i-a' i| ≤ 8 := by linarith only [abs_sub (b' i) (a' i),hu i,hv i]
  have hy (i) : |c' i-a' i| ≤ 8 := by linarith only [abs_sub (c' i) (a' i),hu i,hw i]
  exact (diffBound
    (productBound (diffBound (hb 0) (ha 0)) (diffBound (hc 1) (ha 1)) (hx 0) (hy 1) ht)
    (productBound (diffBound (hc 0) (ha 0)) (diffBound (hb 1) (ha 1)) (hy 0) (hx 1) ht)).trans
    (by linarith)

lemma close_error {P Q : Nodes} (h : Close P Q) (i j k : Fin 8) :
    |det (P i) (P j) (P k) - det (Q i) (Q j) (Q k)| ≤ 72/10^7 := by
  have ht := det_error (h i).1 (h j).1 (h k).1 (h i).2 (h j).2 (h k).2 (by norm_num)
  linarith only [ht]

lemma close_ne {P Q : Nodes} (h : Close P Q) (i j k : Fin 8)
    (hn : 1/3 ≤ |det (Q i) (Q j) (Q k)|) : det (P i) (P j) (P k) ≠ 0 := by
  intro he
  have ht := close_error h i j k
  rw [he,zero_sub,abs_neg] at ht
  linarith only [ht,hn]

lemma close_pos {P Q : Nodes} (h : Close P Q) (i j k : Fin 8)
    (hn : 1/100 ≤ det (Q i) (Q j) (Q k)) : 0 < det (P i) (P j) (P k) := by
  linarith only [(abs_le.mp (close_error h i j k)).1,hn]

lemma inverse_error (hh : |x-y| ≤ 72/10^7) (hy : 1/3 ≤ |y|) :
    |x⁻¹-y⁻¹| ≤ 1/10000 := by
  have hx : 3/10 ≤ |x| := by
    rw [abs_sub_comm] at hh
    linarith only [hy,hh,abs_sub_abs_le_abs_sub y x]
  have hx' := abs_pos.mp (show 0 < |x| by linarith only [hx])
  have hy' := abs_pos.mp (show 0 < |y| by linarith only [hy])
  rw [show x⁻¹-y⁻¹= -(x-y)/(x*y) by field_simp;ring,abs_div,abs_neg,abs_mul,
    div_le_iff₀ (mul_pos (abs_pos.mpr hx') (abs_pos.mpr hy'))]
  linarith only [hh,mul_le_mul hx hy (by norm_num : (0:ℝ) ≤ 1/3) (abs_nonneg _)]

lemma row_error {P Q : Nodes} (h : Close P Q) (i j k : Fin 8)
    (hn : 1/3 ≤ |det (Q i) (Q j) (Q k)|) {m : ℝ} (hx : |x| ≤ m) (hy : |y| ≤ m)
    (hz : |z| ≤ m) :
    (x+y+z) / det (P i) (P j) (P k) ≤ (x+y+z) / det (Q i) (Q j) (Q k) + 3*m/10000 := by
  have ht := inverse_error (close_error h i j k) hn
  have hu : |x+y+z| ≤ 3*m := by
    linarith only [abs_add_le x y,abs_add_le (x+y) z,hx,hy,hz]
  have he := mul_le_mul hu ht (abs_nonneg _) ((abs_nonneg _).trans hu)
  rw [← abs_mul,mul_sub] at he
  rw [div_eq_mul_inv,div_eq_mul_inv]
  linarith only [(abs_le.mp he).2]

end PentMix.Table.Local
