import Spread

/- The normalized integral still clears the required threshold after
a dilation by 197/200. All breakpoints are rational or affine in h. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Chord
variable {P : Set E} {r s : E} {L R M t h : ℝ} {F : E → ℝ}

lemma three_parts {f : ℝ → ℝ} (hi : Integrable f volume) (hp : ∀ x, 0 ≤ f x)
    {u v w a b c d e : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hw : v ≤ w)
    (h₁ : ∀ y ∈ Icc 0 u, M*(a+b*y) ≤ f y)
    (h₂ : ∀ y ∈ Icc u v, M*c ≤ f y)
    (h₃ : ∀ y ∈ Icc v w, M*(d+e*y) ≤ f y) :
    M*(a*u+b*u^2/2+c*(v-u) + (d*(w-v)+e*(w^2-v^2)/2)) ≤ mass f := by
  have low {l r x z : ℝ} (hl : l ≤ r) (hk : ∀ y ∈ Icc l r, M*(x+z*y) ≤ f y) :
      M*(x*(r-l)+z*(r^2-l^2)/2) ≤ ∫ y in Icc l r, f y := by
    have H := setIntegral_mono_on (μ:=volume)
      (Continuous.integrableOn_Icc (show Continuous (fun y : ℝ => M*(x+z*y)) by fun_prop))
      hi.integrableOn measurableSet_Icc hk
    rw [integral_const_mul,affine_int hl] at H
    exact H
  have hz : 0 ≤ ∫ y in Ici w, f y := integral_nonneg (f:=f) hp
  have hm := low (x:=c) (z:=0) hv (by simpa only [zero_mul,add_zero] using h₂)
  rw [mass,side_split hi.integrableOn hu,side_split hi.integrableOn hv,side_split hi.integrableOn hw]
  linarith only [low hu h₁,hm,low hw h₃,hz]

lemma Spread.short (H : Spread P r L R F M t h) (ha : Axis P r s L R)
    (hh : h ≤ 1/2) : M/5 < (197/200:ℝ)^2 * mass (budget P r s F) := by
  have hi := (budget_integral ha H.cont).1
  have hk := two_parts hi (H.nonnegative s) (u:=134/405) (v:=3/8) (by norm_num) (by norm_num)
    (a:=3/4) (b:=-(81/80)) (c:=217/200) (d:=-(81/40)) (M:=M)
    (by
      intro y hy
      have hl := hy.1
      have hr := hy.2
      apply H.bound ha ⟨hl,by linarith⟩
      all_goals first | (right; linarith) | linarith)
    (by
      intro y hy
      have hl := hy.1
      have hr := hy.2
      apply H.bound ha ⟨by linarith,hr⟩
      all_goals first | (right; linarith) | linarith)
  linarith only [hk,H.hm]

lemma Spread.middle (H : Spread P r L R F M t h) (ha : Axis P r s L R)
    (hl : 1/2 ≤ h) (hh : h ≤ 3/5) : M/5 < (197/200:ℝ)^2 * mass (budget P r s F) := by
  have hi := (budget_integral ha H.cont).1
  let w := (217/200-h)*(40/81)
  have hw : 9/50 ≤ w := by unfold w;linarith
  have hw' : w ≤ 3/8 := by unfold w;linarith
  have hk := three_parts hi (H.nonnegative s) (u:=9/50) (v:=w) (w:=3/8) (by norm_num) hw hw'
    (a:=1-h/2) (b:=-(81/80)) (c:=h) (d:=217/200) (e:=-(81/40)) (M:=M)
    (by
      rintro y ⟨hy,hy'⟩
      apply H.bound ha ⟨hy,by linarith⟩
      all_goals first | (right; linarith) | linarith)
    (by
      rintro y ⟨hy,hy'⟩
      unfold w at hy'
      apply H.bound ha ⟨by linarith,by linarith⟩
      all_goals first | (left; linarith) | linarith)
    (by
      rintro y ⟨hy,hy'⟩
      unfold w at hy
      apply H.bound ha ⟨by linarith,hy'⟩
      all_goals first | (left; linarith) | linarith)
  unfold w at hk
  linarith only [hk,H.hm,mul_nonneg H.hm.le (mul_nonneg
    (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)),mul_le_mul_of_nonneg_left hh H.hm.le]

lemma Spread.medium (H : Spread P r L R F M t h) (ha : Axis P r s L R)
    (hl : 3/5 ≤ h) (hh : h ≤ 183/200) : M/5 < (197/200:ℝ)^2 * mass (budget P r s F) := by
  have hi := (budget_integral ha H.cont).1
  have hk := two_parts hi (H.nonnegative s) (u:=97/405) (v:=3/8) (by norm_num) (by norm_num)
    (a:=3/5) (b:=0) (c:=217/200) (d:=-(81/40)) (M:=M)
    (by
      rintro y ⟨hy,hy'⟩
      apply H.bound ha ⟨hy,by linarith⟩
      all_goals first | (left; linarith) | linarith)
    (by
      rintro y ⟨hy,hy'⟩
      apply H.bound ha ⟨by linarith,hy'⟩
      all_goals first | (left; linarith) | linarith)
  linarith only [hk,H.hm]

lemma Spread.long (H : Spread P r L R F M t h) (ha : Axis P r s L R)
    (hl : 183/200 ≤ h) : M/5 < (197/200:ℝ)^2 * mass (budget P r s F) := by
  have hi := (budget_integral ha H.cont).1
  have hh := H.top
  have hk := two_parts hi (H.nonnegative s) (u:=74/2025) (v:=3/8) (by norm_num) (by norm_num)
    (a:=9/10) (b:=0) (c:=487/500) (d:=-(81/40)) (M:=M)
    (by
      rintro y ⟨hy,hy'⟩
      apply H.bound ha ⟨hy,by linarith⟩
      all_goals first | (left; linarith) | linarith)
    (by
      rintro y ⟨hy,hy'⟩
      apply H.bound ha ⟨by linarith,hy'⟩
      all_goals first | (left; linarith) | linarith)
  linarith only [hk,H.hm]

theorem Spread.fifth (H : Spread P r L R F M t h) (ha : Axis P r s L R) :
    M/5 < (197/200:ℝ)^2 * ((volume.real P)⁻¹ * ∫ p in P, F p) := by
  rw [← (budget_integral ha H.cont).2]
  rcases le_total h (1/2) with h₁|h₁
  · exact H.short ha h₁
  rcases le_total h (3/5) with h₂|h₂
  · exact H.middle ha h₁ h₂
  rcases le_total h (183/200) with h₃|h₃
  · exact H.medium ha h₂ h₃
  exact H.long ha h₃

end PentMix.Table.Chord
