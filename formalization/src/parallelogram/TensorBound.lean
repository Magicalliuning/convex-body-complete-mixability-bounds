import CrossMoment

noncomputable section
open MeasureTheory Set CentralInterval SquareFan
namespace ParaShell

variable {F : Plane → ℝ} {p q : ℝ}

lemma BL_swap (hc : Continuous F) (p q : ℝ) : B p (VL q F) = L q (VB p (tr F)) := by
  let G := fun x y => tent p x * (ell q y * F (loc p x,y))
  have hg : Continuous (fun a : Plane => G a.1 a.2) := by
    have := tent_cont p
    have := loc_cont p
    have := ell_cont q
    unfold G
    fun_prop
  have h := U_swap G hg
  have he (x y : ℝ) : G x y = ell q y * (tent p x * F (loc p x,y)) :=
    mul_left_comm _ _ _
  calc
    _ = U (fun x => U (fun y => G x y)) := by
      unfold G
      simp_rw [U_mul (tent p _)]
      rfl
    _ = U (fun y => U (fun x => G x y)) := h
    _ = _ := by
      simp_rw [he,U_mul (ell q _)]
      rfl

lemma LL_swap (hc : Continuous F) (p q : ℝ) : L p (VL q F) = L q (VL p (tr F)) := by
  let G := fun x y => ell p x * (ell q y * F (x,y))
  have hg : Continuous (fun a : Plane => G a.1 a.2) := by
    have := ell_cont p
    have := ell_cont q
    unfold G
    fun_prop
  have h := U_swap G hg
  have he (x y : ℝ) : G x y = ell q y * (ell p x * F (x,y)) :=
    mul_left_comm _ _ _
  calc
    _ = U (fun x => U (fun y => G x y)) := by
      unfold G
      simp_rw [U_mul (ell p _)]
      rfl
    _ = U (fun y => U (fun x => G x y)) := h
    _ = _ := by
      simp_rw [he,U_mul (ell q _)]
      rfl

lemma tensor_split (hc : Continuous F) (p q : ℝ) :
    B p (VB q F) = B p (VR q F) + L q (VR p (tr F)) + L p (VL q F) := by
  have h₁ : B p (VR q F) = B p (VB q F) - B p (VL q F) :=
    B_sub p (VB_c hc q) (VL_c hc q)
  have h₂ : L q (VR p (tr F)) = L q (VB p (tr F)) - L q (VL p (tr F)) :=
    L_sub q (VB_c (tr_c hc) p) (VL_c (tr_c hc) p)
  rw [h₁,h₂, BL_swap hc,LL_swap hc]
  ring

lemma product_affine (hc : Continuous F) (p q : ℝ) :
    L p (VL q F) = av F - 3*p*av (Xpart F) - 3*q*av (Ypart F) +
      9*p*q*av (Xpart (Ypart F)) := by
  let A := fun x => F x - 3*p*Xpart F x
  let C := fun x => A x - 3*q*Ypart F x
  let D := fun x => C x - (-9*p*q)*Xpart (Ypart F) x
  have hx : Continuous (fun x => 3*p*Xpart F x) := by unfold Xpart; fun_prop
  have hy : Continuous (fun x => 3*q*Ypart F x) := by unfold Ypart; fun_prop
  have hm : Continuous (fun x => (-9*p*q)*Xpart (Ypart F) x) := by unfold Xpart Ypart; fun_prop
  have ha : Continuous A := hc.sub hx
  have hd : Continuous C := ha.sub hy
  have he (s z : ℝ) : D (s,z) = ell p s * (ell q z * F (s,z)) := by
    have e := SquareBudget.factorization p q (ell p s) (ell q z) s z
    unfold D C A Xpart Ypart
    simp only [ell,sub_self,mul_zero,zero_mul] at e ⊢
    linarith only [congrArg (fun a => a * F (s,z)) e]
  have h₁ : av D = L p (VL q F) := by
    change U (fun s => U (fun z => D (s,z))) = _
    simp_rw [he,U_mul (ell p _)]
    rfl
  rw [← h₁,show av D = _ from av_sub hd hm,show av C = _ from av_sub ha hy,
    show av A = _ from av_sub hc hx,av_mul,av_mul,av_mul]
  ring

/-- A cost bound uniform in the two prescribed coordinates. -/
lemma tensor_bound (hc : Continuous F) (h : Good F) (hp : |p| ≤ 11/20)
    (hq : |q| ≤ 11/20) :
    2*B p (VB q F) ≤ 48*av F - 6*p*av (Xpart F) - 6*q*av (Ypart F) := by
  have hb := second_residual (tr_c hc) h.flip hp hq
  rw [← av_flip hc] at hb
  rw [tensor_split hc,product_affine hc]
  linarith only [first_residual hc h hp hq,hb,tilt_cost hc h hp hq,h.avg hc]

end ParaShell
