import OffsetTest
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/- Widths on either side of a centroid chord. A function is zero off
its support. Its concavity is only required between positive values. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Chord
variable {f g : ℝ → ℝ} {a b c u v t : ℝ}

def mass (f : ℝ → ℝ) := ∫ x in Ici 0, f x

def moment (f : ℝ → ℝ) := ∫ x in Ici 0, x * f x

structure Side (f : ℝ → ℝ) : Prop where
  start : f 0 = 1
  nn : ∀ x, 0 ≤ f x
  int : IntegrableOn f (Ici 0) volume
  first : IntegrableOn (fun x => x*f x) (Ici 0) volume
  pos : 0 < mass f
  chord : ∀ x y z, 0 ≤ x → x ≤ y → y ≤ z → 0 < f x → 0 < f z →
    (z-y)*f x + (y-x)*f z ≤ (z-x)*f y

def Opposite (f g : ℝ → ℝ) :=
  ∀ x y, 0 ≤ x → 0 ≤ y → 0 < f x → 0 < g y → y*f x + x*g y ≤ x+y

lemma Opposite.symm (h : Opposite f g) : Opposite g f := by
  intro x y hx hy hp hq
  rw [add_comm,add_comm x y]
  exact h y x hy hx hq hp

structure Balanced (f g : ℝ → ℝ) : Prop where
  left : Side f
  right : Side g
  opp : Opposite f g
  total : mass f + mass g = 1
  center : moment f = moment g

lemma Balanced.symm (h : Balanced f g) : Balanced g f :=
  ⟨h.right,h.left,h.opp.symm,by rw [add_comm,h.total],h.center.symm⟩

lemma affine_int (hu : u ≤ v) (a b : ℝ) :
    (∫ x in Icc u v, a+b*x) = a*(v-u) + b*(v^2-u^2)/2 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_add (intervalIntegrable_const) (by
      exact (continuous_const.mul continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id,smul_eq_mul]
  ring

lemma quadratic_int (hu : u ≤ v) (a b c : ℝ) :
    (∫ x in Icc u v, (a+b*x)+c*x^2) =
      a*(v-u)+b*(v^2-u^2)/2+c*(v^3-u^3)/3 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_add (by exact
      (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      (by exact (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul c,integral_pow,intervalIntegral.integral_of_le hu,
    ← integral_Icc_eq_integral_Ioc,affine_int hu]
  norm_num
  ring

lemma side_split (h : IntegrableOn f (Ici a) volume) (ht : a ≤ t) :
    (∫ x in Ici a, f x) = (∫ x in Icc a t, f x) + ∫ x in Ici t, f x := by
  have hi : IntegrableOn f (Icc a t) volume := h.mono_set Icc_subset_Ici_self
  have hj : IntegrableOn f (Ioi t) volume := h.mono_set (Ioi_subset_Ici_self.trans
    (Ici_subset_Ici.mpr ht))
  have hd : Disjoint (Icc a t) (Ioi t) := disjoint_left.mpr fun _ hx hy => (not_lt.mpr hx.2) hy
  rw [integral_Ici_eq_integral_Ioi (x:=t),← setIntegral_union hd measurableSet_Ioi hi hj,
    Icc_union_Ioi_eq_Ici ht]

lemma majorize_head (hi : IntegrableOn f (Ici a) volume) (hu : a ≤ t)
    (hc : Continuous g) (hh : ∀ x ∈ Icc a t, f x ≤ g x)
    (hk : ∀ x, t < x → f x ≤ 0) :
    (∫ x in Ici a, f x) ≤ (∫ x in Icc a t, g x) := by
  have hj : IntegrableOn f (Ioi t) volume :=
    hi.mono_set (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hu))
  have hz : (∫ x in Ioi t, f x) ≤ 0 := by
    simpa only [integral_zero] using setIntegral_mono_on hj
      (integrableOn_zero (μ:=volume) (s:=Ioi t) (ε':=ℝ)) measurableSet_Ioi (fun x hx => hk x hx)
  rw [side_split hi hu,integral_Ici_eq_integral_Ioi (x:=t)]
  exact (add_le_of_nonpos_right hz).trans
    (setIntegral_mono_on (hi.mono_set Icc_subset_Ici_self) hc.integrableOn_Icc measurableSet_Icc hh)

lemma mass_bound (hi : IntegrableOn f (Ici a) volume) {L k : ℝ}
    (hl : 0 ≤ L) (hk : 0 < k)
    (hb : ∀ x, a ≤ x → 0 < f x → f x ≤ L-k*(x-a)) :
    (∫ x in Ici a, f x) ≤ L^2/(2*k) := by
  let t := a+L/k
  have h := le_add_of_nonneg_right (a:=a) (div_nonneg hl hk.le)
  have hu : L = k*(t-a) := by unfold t; rw [add_sub_cancel_left,mul_div_cancel₀ _ hk.ne']
  have hi' : (∫ x in Ici a, f x) ≤ ∫ x in Icc a t, L+k*a+(-k)*x := by
    apply majorize_head hi h (by fun_prop)
    · intro x hx
      rcases lt_or_ge 0 (f x) with hp|hp
      · linarith only [hb x hx.1 hp]
      linarith only [hp,hu,mul_le_mul_of_nonneg_left hx.2 hk.le]
    intro x hx
    by_contra! hp
    have h' : t < x := hx
    linarith only [hu,hb x (h.trans h'.le) hp,hp,mul_lt_mul_of_pos_left h' hk]
  rw [affine_int h] at hi'
  refine hi'.trans (le_of_eq ?_)
  field_simp
  ring

lemma upper (hf : Side f) (hg : Side g) (h : Opposite f g) {x : ℝ} (hx : 0 ≤ x) :
    f x ≤ 1 + (1/(2*mass g))*x := by
  have hv := hg.pos
  rcases hx.eq_or_lt with rfl|hx'
  · simp [hf.start]
  by_contra! hn
  have hp : 0 < f x := lt_trans (by positivity) hn
  let k := (f x - 1)/x
  have hk : 1/(2*mass g) < k := by
    unfold k
    rw [lt_div_iff₀ hx']
    linarith
  have hk' := lt_trans (by positivity) hk
  have hm : mass g ≤ 1^2/(2*k) := by
    apply mass_bound hg.int (by norm_num) hk'
    intro y hy hy'
    have he := h x y hx hy hp hy'
    unfold k
    rw [sub_zero]
    field_simp
    linarith only [he]
  rw [le_div_iff₀ (by positivity)] at hm
  rw [div_lt_iff₀ (by positivity)] at hk
  linarith

end PentMix.Table.Chord
