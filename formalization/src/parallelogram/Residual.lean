import IntervalCut

noncomputable section
open MeasureTheory Set CentralInterval SquareFan
namespace ParaShell

variable {p : ℝ} {f g h : ℝ → ℝ}

lemma U_tent (p : ℝ) : U (tent p) = 1 := by
  unfold tent
  rw [U_add (f := fun _ => 1) (g := fun x => 3*|p| * (width p)^2*(1/2-|x|))
    continuous_const (by fun_prop),U_const,U_mul,
    U_sub (f := fun _ => 1/2) (g := fun x => |x|) continuous_const (by fun_prop),U_const,U_abs]
  ring

lemma B_const (p c : ℝ) : B p (fun _ => c) = c := by
  simp only [B,mul_comm (tent p _) c]
  rw [U_mul,U_tent,mul_one]

lemma B_id (p : ℝ) : B p (fun x => x) = -p := by
  have h₁ : Continuous (fun x => tent p x * loc p x) := (tent_cont p).mul (loc_cont p)
  have h₂ : Continuous (fun x => tent p (-x) * loc p (-x)) := h₁.comp continuous_neg
  have he (x : ℝ) : tent p x * loc p x + tent p (-x) * loc p (-x) = (-2*p)*tent p x := by
    rw [show tent p (-x) = tent p x by simp only [tent,abs_neg]]
    unfold loc pos
    ring
  have ha := U_add h₁ h₂
  simp_rw [he] at ha
  rw [U_mul,U_tent,U_flip (fun x => tent p x * loc p x)] at ha
  unfold B
  linarith only [ha]

lemma L_expand (p : ℝ) (hf : Continuous f) :
    L p f = U f - 3*p * U (fun x => x*f x) := by
  have he (x : ℝ) : ell p x * f x = f x - 3*p * (x * f x) := by
    unfold ell
    ring
  simp only [L,he]
  rw [U_sub hf (g := fun x => 3*p * (x * f x)) (by fun_prop),U_mul]

lemma L_id (p : ℝ) : L p (fun x => x) = -p := by
  rw [L_expand _ continuous_id',U_id]
  simp_rw [← pow_two]
  rw [U_sq]
  ring

lemma L_const (p c : ℝ) : L p (fun _ => c) = c := by
  rw [L_expand _ continuous_const,U_const]
  simp_rw [mul_comm _ c]
  rw [U_mul,U_id]
  ring

lemma B_sub (p : ℝ) (hf : Continuous f) (hg : Continuous g) :
    B p (fun x => f x - g x) = B p f - B p g := by
  simp only [B,mul_sub]
  exact U_sub ((tent_cont p).mul (hf.comp (loc_cont p))) ((tent_cont p).mul (hg.comp (loc_cont p)))

lemma L_sub (p : ℝ) (hf : Continuous f) (hg : Continuous g) :
    L p (fun x => f x - g x) = L p f - L p g := by
  simp only [L,mul_sub]
  exact U_sub ((ell_cont p).mul hf) ((ell_cont p).mul hg)

lemma R_line (p a b : ℝ) (hf : Continuous f) :
    R p (fun x => f x - (a*x-b)) = R p f := by
  have ha : Continuous (fun x : ℝ => a*x) := by fun_prop
  have hb : Continuous (fun x : ℝ => a*x-b) := by fun_prop
  have hb₁ : B p (fun x => a*x) = a * B p (fun x => x) := by
    simp only [B, mul_left_comm (tent p _) a]
    rw [U_mul]
  have hb₂ : L p (fun x => a*x) = a * L p (fun x => x) := by
    simp only [L, mul_left_comm (ell p _) a]
    rw [U_mul]
  rw [R, B_sub p hf hb,L_sub p hf hb,B_sub p ha continuous_const,L_sub p ha continuous_const,
    hb₁,hb₂,B_id,L_id,B_const,L_const,R]
  ring

lemma residual (hp : |p| ≤ 11/20) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hpos : ∀ x ∈ J, ∀ y ∈ J, ∀ z ∈ J, x+y+z=0 → 0 ≤ f x + g y + h z) :
    -(6/5) * (2*(U f + U g + U h)) ≤ R p f ∧
    R p f ≤ 7/10 * (2*(U f + U g + U h)) := by
  let k := fun x => (1/2:ℝ) * (g x + h x)
  have hk : Continuous k := by unfold k; fun_prop
  have hk' : U k = (U g + U h)/2 := by
    unfold k
    rw [U_mul,U_add hg hh]
    ring
  have hpar : Partners 1 f k := by
    intro x hx y hy z hz he
    unfold k
    linarith only [hpos x hx y hy z hz he,hpos x hx z hz y hy (by linarith only [he])]
  obtain ⟨a,ha⟩ := partner_line (by norm_num : (0:ℝ) < 1) hf hk hpar
  let b := U f + 2*U g + 2*U h
  have hb : (mass f 1+4*mass k 1)/(2*1)=b := by
    unfold b
    rw [U,uniform_expect (by norm_num)] at hk' ⊢
    linarith only [hk']
  let v := fun x => f x - (a*x-b)
  have hv : Continuous v := by unfold v; fun_prop
  have hv0 (x : ℝ) (hx : x ∈ J) : 0 ≤ v x := by
    have hx' := ha x hx
    rw [hb] at hx'
    unfold v
    linarith only [hx']
  have he : U v = 2*(U f+U g+U h) := by
    unfold v
    rw [U_sub hf (g := fun x => a*x-b) (by fun_prop),
      U_sub (f := fun x => a*x) (by fun_prop) continuous_const,U_mul,U_id,U_const]
    unfold b
    ring
  have hv' : R p v = R p f := R_line p a b hf
  rw [← hv',← he]
  exact ⟨R_bot hp hv hv0,R_top hp hv hv0⟩

end ParaShell
