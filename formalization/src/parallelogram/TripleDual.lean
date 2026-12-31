import TensorBound

noncomputable section
open MeasureTheory Set CentralInterval SquareFan
namespace ParaShell

def boxQ (r : ℝ) : Set Plane := Icc (-r) r ×ˢ Icc (-r) r
abbrev Big := boxQ (11/10)

lemma sub_big : Q ⊆ Big := by
  exact Set.prod_mono (Icc_subset_Icc (by norm_num) (by norm_num))
    (Icc_subset_Icc (by norm_num) (by norm_num))

def TestN (n : ℕ) (F : Plane → ℝ) : Prop :=
  ∀ v : Fin n → Plane, (∀ i, v i ∈ Big) → ∑ i, v i = 0 → 0 ≤ ∑ i, F (v i)

def Minor (F : Plane → ℝ) : Prop :=
  0 ≤ av F ∧ ∃ a b : ℝ, ∀ x ∈ Big, a*x.1+b*x.2 ≤ F x + 48*av F

variable {F : Plane → ℝ} {p q : ℝ} {f g : ℝ → ℝ}

lemma B_pair (hp : |p| ≤ 11/20) (hf : Continuous f) (hg : Continuous g) {c : ℝ}
    (h : ∀ x ∈ J, c ≤ f (loc p x) + g (loc p (-x))) : c ≤ B p f + B p g := by
  have ht := tent_cont p
  have hl := loc_cont p
  have hf' : Continuous (fun x => tent p x * f (loc p x)) := by fun_prop
  have hg' : Continuous (fun x => tent p (-x) * g (loc p (-x))) := by fun_prop
  rw [← B_const p c, B,B,B,← U_flip (fun x => tent p x * g (loc p x)),← U_add hf' hg']
  apply U_mono (by fun_prop) (hf'.add hg')
  intro u hu
  change tent p u * c ≤ tent p u * f (loc p u) + tent p (-u) * g (loc p (-u))
  rw [show tent p (-u) = tent p u by simp [tent],← mul_add]
  exact mul_le_mul_of_nonneg_left (h u hu) (tent_pos hp hu)

lemma test_three (h : TestN 3 F) {x y z : Plane} (hx : x ∈ Big)
    (hy : y ∈ Q) (hz : z ∈ Q) (he : x+y+z=0) : 0 ≤ F x + F y + F z := by
  have hm : ∀ i : Fin 3, ![x,y,z] i ∈ Big := by
    intro i
    fin_cases i
    · exact hx
    · exact sub_big hy
    · exact sub_big hz
  have ha := h _ hm (by rw [Fin.sum_univ_three]; exact he)
  rw [Fin.sum_univ_three] at ha
  exact ha

lemma test_pair (hc : Continuous F) (h : TestN 3 F) {a : Plane} (ha : a ∈ Big)
    (hp : |a.1/2| ≤ 11/20) (hq : |a.2/2| ≤ 11/20) :
    -F a ≤ 2*B (a.1/2) (VB (a.2/2) F) := by
  rw [two_mul]
  apply B_pair hp (VB_c hc _) (VB_c hc _)
  intro u hu
  apply B_pair hq (row_c hc _) (row_c hc _)
  intro v hv
  have neg {w : ℝ} (hw : w ∈ J) : -w ∈ J := by
    exact ⟨by linarith only [hw.2],by linarith only [hw.1]⟩
  have hb : (loc (a.1/2) u,loc (a.2/2) v) ∈ Q := ⟨loc_mem hp hu,loc_mem hq hv⟩
  have hd : (loc (a.1/2) (-u),loc (a.2/2) (-v)) ∈ Q :=
    ⟨loc_mem hp (neg hu),loc_mem hq (neg hv)⟩
  have he : a + (loc (a.1/2) u,loc (a.2/2) v) +
      (loc (a.1/2) (-u),loc (a.2/2) (-v)) = 0 := by
    ext <;> simp [loc,pos] <;> ring
  unfold row
  linarith only [test_three h ha hb hd he]

theorem triple_minor (hc : Continuous F) (h : TestN 3 F) : Minor F := by
  have hg : Good F := fun _ hx _ hy _ hz he => test_three h (sub_big hx) hy hz he
  refine ⟨hg.avg hc,3*av (Xpart F),3*av (Ypart F),?_⟩
  intro a ha
  have hp : |a.1/2| ≤ 11/20 := abs_le.mpr
    ⟨by linarith only [ha.1.1],by linarith only [ha.1.2]⟩
  have hq : |a.2/2| ≤ 11/20 := abs_le.mpr
    ⟨by linarith only [ha.2.1],by linarith only [ha.2.2]⟩
  linarith only [test_pair hc h ha hp hq,tensor_bound hc hg hp hq]

end ParaShell
