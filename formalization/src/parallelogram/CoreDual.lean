import Quadrants

noncomputable section
open MeasureTheory Set CentralInterval SquareFan
namespace ParaShell

def Core (k : ℝ) (F : Plane → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ x ∈ Q, a*x.1 + b*x.2 ≤ F x + k*av F

variable {F G : Plane → ℝ} {k : ℝ}

lemma test_four (h : TestN 4 F) {x y z w : Plane} (hx : x ∈ Big)
    (hy : y ∈ Q) (hz : z ∈ Q) (hw : w ∈ Q) (he : x+y+z+w=0) :
    0 ≤ F x + F y + F z + F w := by
  have hm : ∀ i : Fin 4, ![x,y,z,w] i ∈ Big := by
    intro i
    fin_cases i
    · exact hx
    · exact sub_big hy
    · exact sub_big hz
    · exact sub_big hw
  have ha := h _ hm (by rw [Fin.sum_univ_four]; exact he)
  rw [Fin.sum_univ_four] at ha
  exact ha

lemma test_five (h : TestN 5 F) {x y z t w : Plane} (hx : x ∈ Big)
    (hy : y ∈ Q) (hz : z ∈ Q) (ht : t ∈ Q) (hw : w ∈ Q) (he : x+y+z+t+w=0) :
    0 ≤ F x + F y + F z + F t + F w := by
  have hm : ∀ i : Fin 5, ![x,y,z,t,w] i ∈ Big := by
    intro i
    fin_cases i
    · exact hx
    · exact sub_big hy
    · exact sub_big hz
    · exact sub_big ht
    · exact sub_big hw
  have ha := h _ hm (by rw [Fin.sum_univ_five]; exact he)
  rw [Fin.sum_univ_five] at ha
  exact ha

lemma core_of_test (hc : Continuous G) (ha : av G = k*av F)
    (h : ∀ x ∈ Q, Test (-x) G (-F x)) : Core k F := by
  refine ⟨eastSlope G/4,northSlope G/4,?_⟩
  intro x hx
  have he := point_bound hc (Q_neg hx) (h x hx)
  have he' : avg G = av G := square_avg hc
  rw [he',ha,Prod.fst_neg,Prod.snd_neg] at he
  linarith only [he]

lemma core_four (hc : Continuous F) (h : TestN 4 F) : Core 3 F := by
  apply core_of_test (G := fun x => 3*F x) (by fun_prop) (av_mul 3 F)
  intro x hx y hy z hz w hw he
  have hh : x+y+z+w=0 := by
    rw [add_assoc,add_assoc,← add_assoc y z w,he,add_neg_cancel]
  linarith only [test_four h (sub_big hx) hy hz hw hh]

lemma core_five (hc : Continuous F) (h : TestN 5 F) : Core 4 F := by
  apply core_of_test (doubled_c hc) (av_doubled hc)
  intro x hx y hy z hz w hw he
  have aux {a b c : Plane} (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q)
      (he' : a+b+c = -x) : 0 ≤ F x + F a + F b + 1/2*fourTiles F c := by
    apply tiles_test hc
    intro d hd e he hd'
    apply test_five h (sub_big hx) ha hb hd he
    rw [add_assoc _ d e,hd',add_assoc,add_assoc,← add_assoc a b c,he',add_neg_cancel]
  have h₁ := aux hy hz hw he
  have h₂ := aux hz hw hy (by rw [← he]; abel)
  have h₃ := aux hw hy hz (by rw [← he]; abel)
  unfold doubled
  linarith only [h₁,h₂,h₃]

def adjusted (F : Plane → ℝ) (k a b : ℝ) (x : Plane) :=
  F x + k*av F - (a*x.1 + b*x.2)

lemma adj_c (hc : Continuous F) (k a b : ℝ) : Continuous (adjusted F k a b) := by
  unfold adjusted
  fun_prop

lemma av_adjusted (hc : Continuous F) (k a b : ℝ) :
    av (adjusted F k a b) = (k+1)*av F := by
  have h₁ : av (fun x => a*x.1) = 0 := by
    change U (fun s => U (fun _ => a*s)) = 0
    simp_rw [U_const]
    rw [U_mul,U_id,mul_zero]
  have h₂ : av (fun x => b*x.2) = 0 := by
    change U (fun _ => U (fun z => b*z)) = 0
    rw [U_mul,U_id,mul_zero,U_const]
  unfold adjusted
  rw [av_sub (F := fun x => F x + k*av F) (G := fun x => a*x.1+b*x.2)
    (by fun_prop) (by fun_prop),av_add hc continuous_const,
    av_add (F := fun x => a*x.1) (G := fun x => b*x.2) (by fun_prop) (by fun_prop),
    h₁,h₂,av_const]
  ring

end ParaShell
