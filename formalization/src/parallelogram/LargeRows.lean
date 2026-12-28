import CoreDual

/- For each point of the expanded square, centre three or four
partners at its negative divided by their number. -/
noncomputable section
open MeasureTheory Set CentralInterval SquareFan
namespace ParaShell

def shift (k : ℝ) (x y : Plane) : Plane :=
  (pos (x.1/k) (3/5) y.1, pos (x.2/k) (3/5) y.2)

variable {F : Plane → ℝ} {k : ℝ} {x y : Plane}

lemma shift_c (k : ℝ) (x : Plane) : Continuous (shift k x) := by
  unfold shift pos
  fun_prop

lemma domain_shift {s : ℝ} (hk : 3 ≤ k) (hs : s ∈ Icc (-(11/10:ℝ)) (11/10)) :
    |s/k| + 3/5 ≤ 1 := by
  have hk' : 0 < k := by linarith
  rw [abs_div,abs_of_pos hk']
  have : |s|/k ≤ 2/5 := (div_le_iff₀ hk').mpr (by linarith [abs_le.mpr hs])
  linarith

lemma shift_mem (hk : 3 ≤ k) (hx : x ∈ Big) (hy : y ∈ Q) : shift k x y ∈ Q :=
  ⟨pos_mem (by norm_num) (domain_shift hk hx.1) hy.1,
    pos_mem (by norm_num) (domain_shift hk hx.2) hy.2⟩

lemma shift_bound (hc : Continuous F) (hf : ∀ z ∈ Q, 0 ≤ F z)
    (hk : 3 ≤ k) (hx : x ∈ Big) :
    9/25 * av (F ∘ shift k x) ≤ av F := by
  have hh := hc.comp (shift_c k x)
  have hv := V_c hc
  let f := V (F ∘ shift k x)
  let g := fun u => V F (pos (x.1/k) (3/5) u)
  have h₁ : U (fun u => 3/5 * f u) ≤ U g := by
    have hf' : Continuous f := V_c hh
    apply U_mono (by fun_prop) (by unfold g pos; fun_prop)
    intro u hu
    have ha := pos_mem (by norm_num) (domain_shift hk hx.1) hu
    exact U_small (by norm_num) (domain_shift hk hx.2)
      (row_c hc (pos (x.1/k) (3/5) u)) (fun z hz => hf _ ⟨ha,hz⟩)
  rw [U_mul] at h₁
  have h₂ : 3/5 * U g ≤ av F := U_small (by norm_num) (domain_shift hk hx.1)
    hv (fun s hs => U_nonneg (fun z hz => hf (s,z) ⟨hs,hz⟩))
  change 9/25 * U f ≤ av F
  linarith only [h₁,h₂]

lemma avg_three {c : ℝ} (hc : Continuous F)
    (h : ∀ y ∈ Q, ∀ z ∈ Q, ∀ w ∈ Q, y+z+w=0 → 0 ≤ c + F y + F z + F w) :
    0 ≤ c + 3*av F := by
  have hg : Good (fun x => F x + c/3) := by
    intro y hy z hz w hw he
    linarith only [h y hy z hz w hw he]
  have ha := hg.avg (by fun_prop)
  rw [av_add hc continuous_const,av_const] at ha
  linarith only [ha]

lemma avg_four {c : ℝ} (hc : Continuous F)
    (h : ∀ y ∈ Q, 0 ≤ c + F y + F (-y) + F y + F (-y)) :
    0 ≤ c + 4*av F := by
  have hn : Continuous (fun y => F (-y)) := by fun_prop
  have h₀ := av_nonneg (F := fun y => c + 2 * (F y + F (-y))) (by
    intro y hy
    linarith only [h y hy])
  rw [av_add continuous_const (G := fun y => 2 * (F y + F (-y))) (by fun_prop),
    av_const,av_mul,av_add hc hn,av_neg] at h₀
  linarith only [h₀]

lemma sum_shift_three (x y z w : Plane) (he : y+z+w=0) :
    x + shift 3 x y + shift 3 x z + shift 3 x w = 0 := by
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at h₁ h₂
  ext <;> simp [shift,pos] <;> linarith

lemma sum_shift_four (x y : Plane) :
    x + shift 4 x y + shift 4 x (-y) + shift 4 x y + shift 4 x (-y) = 0 := by
  ext <;> simp [shift,pos] <;> ring

lemma four_shift (hc : Continuous F) (h : TestN 4 F) (a b : ℝ) (hx : x ∈ Big) :
    0 ≤ (F x - (a*x.1+b*x.2) - 9*av F) + 3*av (adjusted F 3 a b ∘ shift 3 x) := by
  apply avg_three ((adj_c hc _ _ _).comp (shift_c 3 x))
  intro y hy z hz w hw he
  have hm {d : Plane} (hd : d ∈ Q) := shift_mem (show (3:ℝ) ≤ 3 by norm_num) hx hd
  have he' := sum_shift_three x y z w he
  have ht := test_four h hx (hm hy) (hm hz) (hm hw) he'
  have h₁ := congrArg Prod.fst he'
  have h₂ := congrArg Prod.snd he'
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at h₁ h₂
  simp only [Function.comp_apply,adjusted]
  linarith only [ht,congrArg (a * ·) h₁,congrArg (b * ·) h₂]

lemma five_shift (hc : Continuous F) (h : TestN 5 F) (a b : ℝ) (hx : x ∈ Big) :
    0 ≤ (F x - (a*x.1+b*x.2) - 16*av F) + 4*av (adjusted F 4 a b ∘ shift 4 x) := by
  apply avg_four ((adj_c hc _ _ _).comp (shift_c 4 x))
  intro y hy
  have hm {d : Plane} (hd : d ∈ Q) := shift_mem (show (3:ℝ) ≤ 4 by norm_num) hx hd
  have he := sum_shift_four x y
  have ht := test_five h hx (hm hy) (hm (Q_neg hy)) (hm hy) (hm (Q_neg hy)) he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero] at h₁ h₂
  simp only [Function.comp_apply,adjusted]
  linarith only [ht,congrArg (a * ·) h₁,congrArg (b * ·) h₂]

theorem four_minor (hc : Continuous F) (h : TestN 4 F) : Minor F := by
  obtain ⟨a,b,hab⟩ := core_four hc h
  have h₀ : ∀ y ∈ Q, 0 ≤ adjusted F 3 a b y := fun y hy => sub_nonneg.mpr (hab y hy)
  have ha := av_nonneg h₀
  rw [av_adjusted hc] at ha
  refine ⟨by linarith, a,b,?_⟩
  intro z hz
  have hb := shift_bound (adj_c hc _ _ _) h₀ le_rfl hz
  rw [av_adjusted hc] at hb
  linarith only [four_shift hc h a b hz,hb,ha]

theorem five_minor (hc : Continuous F) (h : TestN 5 F) : Minor F := by
  obtain ⟨a,b,hab⟩ := core_five hc h
  have h₀ : ∀ y ∈ Q, 0 ≤ adjusted F 4 a b y := fun y hy => sub_nonneg.mpr (hab y hy)
  have ha := av_nonneg h₀
  rw [av_adjusted hc] at ha
  refine ⟨by linarith, a,b,?_⟩
  intro z hz
  have hb := shift_bound (adj_c hc _ _ _) h₀ (by norm_num : (3:ℝ) ≤ 4) hz
  rw [av_adjusted hc] at hb
  linarith only [five_shift hc h a b hz,hb,ha]

end ParaShell
