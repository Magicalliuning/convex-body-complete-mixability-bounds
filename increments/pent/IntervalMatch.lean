import CentroidChord

/- Couple subintervals by two point reflections. The ordered endpoints
are real numbers. Only four consecutive sums are available. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Chord
variable {F G : ℝ → ℝ} {M a b c d s h z p q : ℝ}

def onLine (F G : ℝ → ℝ) (a b c d M s : ℝ) :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, x+y=s → M ≤ F x + G y

def fourLines (F G : ℝ → ℝ) (a b c d M s h : ℝ) :=
  onLine F G a b c d M s ∧ onLine F G a b c d M (s+h) ∧
  onLine F G a b c d M (s+h+h) ∧ onLine F G a b c d M (s+h+h+h)

structure Cost (F : ℝ → ℝ) : Prop where
  cont : Continuous F
  nn : ∀ x, 0 ≤ F x

def charge (F : ℝ → ℝ) (a b : ℝ) := ∫ x in Icc a b, F x

lemma Cost.mono (hf : Cost F) (hap : a ≤ p) (hqb : q ≤ b) :
    charge F p q ≤ charge F a b := by
  refine setIntegral_mono_set hf.cont.integrableOn_Icc
    (Filter.Eventually.of_forall hf.nn) ?_
  exact Filter.Eventually.of_forall (fun _ hx => ⟨hap.trans hx.1,hx.2.trans hqb⟩)

lemma Cost.split (hf : Cost F) (ha : a ≤ p) (hb : p ≤ b) :
    charge F a p + charge F p b = charge F a b := by
  unfold charge
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha,← intervalIntegral.integral_of_le hb,
    ← intervalIntegral.integral_of_le (ha.trans hb)]
  exact intervalIntegral.integral_add_adjacent_intervals (hf.cont.intervalIntegrable _ _)
    (hf.cont.intervalIntegrable _ _)

lemma Cost.ends (hf : Cost F) (hap : a ≤ p) (hpq : p ≤ q) (hqb : q ≤ b) {e : ℝ} (he : e ≤ b) :
    charge F a p + charge F q e ≤ charge F a b := by
  rw [← hf.split hap (hpq.trans hqb)]
  exact add_le_add le_rfl (hf.mono hpq he)

lemma block (hf : Cost F) (hg : Cost G) (hz : 0 ≤ z)
    (hp : ∀ x ∈ Icc a (a+z), M ≤ F x + G (a+b+z-x)) :
    M*z ≤ charge F a (a+z) + charge G b (b+z) := by
  have ha : a ≤ a+z := le_add_of_nonneg_right hz
  have hb : b ≤ b+z := le_add_of_nonneg_right hz
  let H := fun x => G (a+b+z-x)
  have hh : Continuous H := hg.cont.comp (continuous_const.sub continuous_id)
  have he := setIntegral_mono_on (f:=fun _ : ℝ => M)
    (integrableOn_const (μ:=volume) (isCompact_Icc.measure_lt_top.ne))
    (hf.cont.integrableOn_Icc.add hh.integrableOn_Icc) measurableSet_Icc hp
  simp only [Pi.add_apply] at he
  rw [setIntegral_const,Real.volume_real_Icc,add_sub_cancel_left,max_eq_left hz,smul_eq_mul,
    mul_comm,integral_add hf.cont.integrableOn_Icc hh.integrableOn_Icc] at he
  have hsub : (∫ x in Icc a (a+z), H x) = charge G b (b+z) := by
    unfold H charge
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ha,← intervalIntegral.integral_of_le hb,
      intervalIntegral.integral_comp_sub_left,show a+b+z-(a+z)=b by ring,
      show a+b+z-a=b+z by ring]
  rw [hsub] at he
  exact he

lemma onLine.piece (hl : onLine F G a b c d M s) (hf : Cost F) (hg : Cost G)
    (hz : 0 ≤ z) (h₁ : a ≤ p) (h₂ : p+z ≤ b) (h₃ : c ≤ q) (h₄ : q+z ≤ d)
    (hs : p+q+z=s) :
    M*z ≤ charge F p (p+z) + charge G q (q+z) := by
  refine block hf hg hz ?_
  intro x hx
  exact hl x ⟨h₁.trans hx.1,hx.2.trans h₂⟩ _
    ⟨by linarith only [h₃,hx.2],by linarith only [h₄,hx.1]⟩ (by linarith only [hs])

lemma onLine.usable (hl : onLine F G a b c d M s) (hf : Cost F) (hg : Cost G)
    (hz : 0 ≤ z) (h₁ : z ≤ b-a) (h₂ : z ≤ d-c) (ha : a+c+z ≤ s) (hb : s ≤ b+d-z) :
    M*z ≤ charge F a b + charge G c d := by
  let p := max a (s-d)
  let q := s-z-p
  have hp : a ≤ p := le_max_left _ _
  have hp' : p+z ≤ b := by unfold p;rcases max_choice a (s-d) with h|h <;> rw [h] <;> linarith
  have hq : c ≤ q := by unfold q p;rcases max_choice a (s-d) with h|h <;> rw [h] <;> linarith
  have hq' : q+z ≤ d := by unfold q; linarith only [show s-d ≤ p from le_max_right _ _]
  exact le_trans (hl.piece hf hg hz hp hp' hq hq' (by unfold q;ring))
    (add_le_add (hf.mono hp hp') (hg.mono hq hq'))

lemma crossing_pair (hf : Cost F) (hg : Cost G)
    (_hz : 0 ≤ z) (h₁ : z ≤ b-a) (h₂ : z ≤ d-c)
    (hu : h+z ≤ b-a+(d-c)) (hw : z ≤ h ∨ 3*z ≤ b-a+(d-c))
    (hl : onLine F G a b c d M s) (hr : onLine F G a b c d M (s+h))
    (hs : s < a+c+z) (ht : b+d-z < s+h) :
    M*z ≤ charge F a b + charge G c d := by
  have hz' : z ≤ h := hw.elim id (by intro k;linarith only [hs,ht,k])
  let w := s-a-c
  have hwp : 0 ≤ w := by unfold w;linarith only [hu,ht]
  have hwz : w ≤ z := by unfold w;linarith only [hs]
  have hlow := hl.piece hf hg hwp le_rfl (by linarith only [hwz,h₁])
    le_rfl (by linarith only [hwz,h₂]) (by unfold w;ring)
  let p := min b (a+h)
  let q := a+c+h+z-p
  have hp : p ≤ b := min_le_left _ _
  have hp' : a+z ≤ p := le_min (by linarith only [h₁]) (by linarith only [hz'])
  have hq : q ≤ d := by
    unfold q p
    rcases min_choice b (a+h) with k|k <;> rw [k] <;> linarith only [hu,h₂]
  have hq' : c+z ≤ q := by unfold q;linarith only [show p ≤ a+h from min_le_right _ _]
  have hhigh := hr.piece (p:=p-(z-w)) (q:=q-(z-w)) hf hg (sub_nonneg.mpr hwz)
    (by linarith only [hp',hwp]) (by linarith only [hp])
    (by linarith only [hq',hwp]) (by linarith only [hq])
    (by unfold q w;ring)
  rw [sub_add_cancel,sub_add_cancel] at hhigh
  have hF := hf.ends (a:=a) (p:=a+w) (q:=p-(z-w)) (b:=b) (e:=p)
    (by linarith only [hwp]) (by linarith only [hp']) (by linarith only [hp,hwz]) hp
  have hG := hg.ends (a:=c) (p:=c+w) (q:=q-(z-w)) (b:=d) (e:=q)
    (by linarith only [hwp]) (by linarith only [hq']) (by linarith only [hq,hwz]) hq
  linarith only [hlow,hhigh,hF,hG]

theorem match_intervals (hf : Cost F) (hg : Cost G)
    (hz : 0 ≤ z) (h₁ : z ≤ b-a) (h₂ : z ≤ d-c)
    (hu : h+z ≤ b-a+(d-c)) (hw : z ≤ h ∨ 3*z ≤ b-a+(d-c))
    (hl : fourLines F G a b c d M s h)
    (hlo : s ≤ b+d-z) (hhi : a+c+z ≤ s+h+h+h) :
    M*z ≤ charge F a b + charge G c d := by
  obtain ⟨h₀,hA,hB,hC⟩ := hl
  by_cases p : a+c+z ≤ s
  · exact h₀.usable hf hg hz h₁ h₂ p hlo
  by_cases q : s+h ≤ b+d-z
  · by_cases r : a+c+z ≤ s+h
    · exact hA.usable hf hg hz h₁ h₂ r q
    by_cases k : s+h+h ≤ b+d-z
    · by_cases l : a+c+z ≤ s+h+h
      · exact hB.usable hf hg hz h₁ h₂ l k
      by_cases n : s+h+h+h ≤ b+d-z
      · exact hC.usable hf hg hz h₁ h₂ hhi n
      exact crossing_pair hf hg hz h₁ h₂ hu hw hB hC (lt_of_not_ge l) (lt_of_not_ge n)
    exact crossing_pair hf hg hz h₁ h₂ hu hw hA hB (lt_of_not_ge r) (lt_of_not_ge k)
  exact crossing_pair hf hg hz h₁ h₂ hu hw h₀ hA (lt_of_not_ge p) (lt_of_not_ge q)

end PentMix.Table.Chord
