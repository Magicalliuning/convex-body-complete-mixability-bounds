import TriFibres
import Tables

/-! On the triangle 0 ≤ x ≤ 1, |y| ≤ 1-x, the horizontal coordinates
are affine functions of a single point of the standard simplex.
For four outputs use rows (1,b,0,0), (0,0,1,b), (b,0,0,1) with b=1/3.
For five use (1,b,0,0,0), (0,0,1,b,0), (b,0,0,0,1) with b=2/3. -/
noncomputable section
open MeasureTheory Set
namespace RegularMix.Triangular
open Slice
open P5 (seg col tri prim prim_zero)

private lemma columns4 {f : ℝ → ℝ} (hf : Continuous f) :
    tri f 1 0 (1/3) + tri f (1/3) 0 0 + tri f 0 1 0 + tri f 0 (1/3) 1 =
    4 * prim (prim f) 1 := by
  rw [tri_eval hf (p:=1) (q:=0) (r:=1/3) (u := -1) (v := -3/2) (w := 3)
      (by norm_num) (by norm_num) (by norm_num),
    zero_pair hf (p:=1/3) (s:=3) (by norm_num), tri_swap f 0 1 0,
    zero_pair hf (p:=1) (s:=1) (by norm_num),
    tri_eval hf (p:=0) (q:=1/3) (r:=1) (u:=3) (v:=1) (w:=3/2)
      (by norm_num) (by norm_num) (by norm_num), prim_zero]
  ring

private lemma columns5 {f : ℝ → ℝ} (hf : Continuous f) :
    tri f 1 0 (2/3) + tri f (2/3) 0 0 + tri f 0 1 0 + tri f 0 (2/3) 0 +
    prim (prim f) 1 = 5 * prim (prim f) 1 := by
  rw [tri_eval hf (p:=1) (q:=0) (r:=2/3) (u:=-1) (v:=-3) (w:=3/2)
      (by norm_num) (by norm_num) (by norm_num),
    tri_swap f 0 (2/3) 0, zero_pair hf (p:=2/3) (s:=3/2) (by norm_num),
    tri_swap f 0 1 0, zero_pair hf (p:=1) (s:=1) (by norm_num), prim_zero]
  ring

private lemma horizontal4 {f : ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ∀ c ∈ Icc (0:ℝ) 1,
      ∀ d ∈ Icc (0:ℝ) 1, a+b+c+d = 4/3 → 0 ≤ f a + f b + f c + f d) :
    0 ≤ ∫ x in (0:ℝ)..1, w x * f x := by
  let g (p q r : ℝ) (v : ℝ × ℝ) := f (sample p q r v)
  have hc (p q r : ℝ) : Continuous (g p q r) := hf.comp (sample_cont p q r)
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hb : (1:ℝ)/3 ∈ Icc (0:ℝ) 1 := by norm_num
  have h : 0 ≤ mean2 (fun v => g 1 0 (1/3) v + g (1/3) 0 0 v + g 0 1 0 v + g 0 (1/3) 1 v) := by
    apply mean2_nonneg
    intro s hs u hu
    exact hp _ (sample_mem h1 h0 hb hs hu) _ (sample_mem hb h0 h0 hs hu)
      _ (sample_mem h0 h1 h0 hs hu) _ (sample_mem h0 hb h1 hs hu)
      (by unfold sample col seg; ring)
  have ha := hc 1 0 (1/3)
  have hbb := hc (1/3) 0 0
  have hcc := hc 0 1 0
  have hd := hc 0 (1/3) 1
  have hab : Continuous (fun v => g 1 0 (1/3) v + g (1/3) 0 0 v) := ha.add hbb
  have habc : Continuous (fun v => g 1 0 (1/3) v + g (1/3) 0 0 v + g 0 1 0 v) := hab.add hcc
  rw [mean2_add habc hd, mean2_add hab hcc, mean2_add ha hbb] at h
  unfold g at h
  rw [mean2_tri hf one_ne_zero, mean2_tri hf (by norm_num : (1:ℝ)/3 ≠ 0),
    mean2_tri hf zero_ne_one, mean2_tri hf (by norm_num : (0:ℝ) ≠ 1/3), columns4 hf] at h
  unfold w
  rw [affine_one hf]
  linarith

private lemma horizontal5 {f : ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1, ∀ c ∈ Icc (0:ℝ) 1,
      ∀ d ∈ Icc (0:ℝ) 1, ∀ e ∈ Icc (0:ℝ) 1, a+b+c+d+e = 5/3 →
      1/3 ≤ a+d → a+d ≤ 1 → 0 ≤ f a + f b + f c + f d + f e) :
    0 ≤ ∫ x in (0:ℝ)..1, w x * f x := by
  let g (p q r : ℝ) (v : ℝ × ℝ) := f (sample p q r v)
  have hc (p q r : ℝ) : Continuous (g p q r) := hf.comp (sample_cont p q r)
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hb : (2:ℝ)/3 ∈ Icc (0:ℝ) 1 := by norm_num
  have h : 0 ≤ mean2 (fun v => g 1 0 (2/3) v + g (2/3) 0 0 v + g 0 1 0 v +
      g 0 (2/3) 0 v + g 0 0 1 v) := by
    apply mean2_nonneg
    intro s hs u hu
    refine hp _ (sample_mem h1 h0 hb hs hu) _ (sample_mem hb h0 h0 hs hu)
      _ (sample_mem h0 h1 h0 hs hu) _ (sample_mem h0 hb h0 hs hu)
      _ (sample_mem h0 h0 h1 hs hu) ?_ ?_ ?_
    · unfold sample col seg; ring
    · unfold sample col seg
      dsimp
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hu.2)]
    · unfold sample col seg
      dsimp
      nlinarith [hs.1, hs.2, hu.1, hu.2]
  have ha := hc 1 0 (2/3)
  have hbb := hc (2/3) 0 0
  have hcc := hc 0 1 0
  have hd := hc 0 (2/3) 0
  have he := hc 0 0 1
  have hab : Continuous (fun v => g 1 0 (2/3) v + g (2/3) 0 0 v) := ha.add hbb
  have habc : Continuous (fun v => g 1 0 (2/3) v + g (2/3) 0 0 v + g 0 1 0 v) := hab.add hcc
  have habcd : Continuous (fun v => g 1 0 (2/3) v + g (2/3) 0 0 v + g 0 1 0 v +
      g 0 (2/3) 0 v) := habc.add hd
  rw [mean2_add habcd he, mean2_add habc hd, mean2_add hab hcc, mean2_add ha hbb] at h
  unfold g at h
  rw [mean2_tri hf one_ne_zero, mean2_tri hf (by norm_num : (2:ℝ)/3 ≠ 0),
    mean2_tri hf zero_ne_one, mean2_tri hf (by norm_num : (0:ℝ) ≠ 2/3),
    mean2_diag hf, columns5 hf] at h
  unfold w
  rw [affine_one hf]
  linarith

theorem triangle4 (θ : ℝ) : Joint (polygon 3 0 1 θ) 4 0 := by
  refine of_test (by decide) θ (by norm_num : (0:ℝ) < 3) (by positivity : 0 < Real.sqrt 3)
    (show (3:ℝ)*(1/3) = 1 by norm_num) w_cont (fun _ hx => (wm hx).1)
    ⟨1/2, by norm_num, by norm_num [w]⟩ (chart_mem θ) ?_
  intro F hF ht
  apply horizontal4 (vertical_cont w_cont hF)
  intro a ha b hb c hc d hd hs
  exact fibres4 hF ht ha hb hc hd hs

theorem triangle5 (θ : ℝ) : Joint (polygon 3 0 1 θ) 5 0 := by
  refine of_test (by decide) θ (by norm_num : (0:ℝ) < 3) (by positivity : 0 < Real.sqrt 3)
    (show (3:ℝ)*(1/3) = 1 by norm_num) w_cont (fun _ hx => (wm hx).1)
    ⟨1/2, by norm_num, by norm_num [w]⟩ (chart_mem θ) ?_
  intro F hF ht
  apply horizontal5 (vertical_cont w_cont hF)
  intro a ha b hb c hc d hd e he hs hu hv
  exact fibres5 hF ht ha hb hc hd he hs hu hv

end RegularMix.Triangular
end
