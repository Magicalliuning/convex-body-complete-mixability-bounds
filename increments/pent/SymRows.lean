import PentagonFlat

/- Symmetrizing before testing also permits coincident entries. -/
noncomputable section
open MeasureTheory
namespace PentMix.Table.Five
variable {P : Set E} {s a b c d e : E} {f : C(E,ℝ)} {n : ℕ}

def row (f : C(E,ℝ)) (a b c : E) : ℝ :=
  (tri f a b c + tri f b c a + tri f c a b +
    tri f a c b + tri f c b a + tri f b a c) / 6

lemma row_rot (f : C(E,ℝ)) (a b c : E) : row f b c a = row f a b c := by unfold row; ring
lemma row_swap (f : C(E,ℝ)) (a b c : E) : row f b a c = row f a b c := by unfold row; ring

lemma row_area_eq (hp : IsPentagon P) (f : C(E,ℝ)) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) :
    det a b c * (2 * row f a b c) = circulation (edgeInt P f) a b c := by
  have h₀ := row_area hp f ha hb hc
  have h₁ := row_area hp f hb hc ha
  have h₂ := row_area hp f hc ha hb
  have h₃ := row_area hp f ha hc hb
  have h₄ := row_area hp f hc hb ha
  have h₅ := row_area hp f hb ha hc
  rw [det_next] at h₁
  rw [det_next,det_next] at h₂
  rw [det_last_swap] at h₃
  rw [det_next a c b,det_last_swap] at h₄
  rw [det_swap] at h₅
  have hh := (edgeInt_law hp.1 f).1
  unfold row circulation
  unfold circulation at h₀ h₁ h₂ h₃ h₄ h₅
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,hh a b,hh b c,hh c a]

lemma row_tri (hp : IsPentagon P) (f : C(E,ℝ)) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) :
    det a b c * row f a b c = det a b c * tri f a b c := by
  linarith only [row_area_eq hp f ha hb hc,row_area hp f ha hb hc]

lemma row_sum (hp : IsPentagon P) (hf : ∀ x ∈ Dual.slice n P s, 0 ≤ ∑ i, f (x i))
    {u v w : Fin n → E}
    (hu : u ∈ Dual.slice n P s) (hv : v ∈ Dual.slice n P s) (hw : w ∈ Dual.slice n P s) :
    0 ≤ ∑ i, row f (u i) (v i) (w i) := by
  simp only [row,← Finset.sum_div,Finset.sum_add_distrib]
  exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (tri_nonneg hp.2.1 hf hu hv hw) (tri_nonneg hp.2.1 hf hv hw hu))
    (tri_nonneg hp.2.1 hf hw hu hv)) (tri_nonneg hp.2.1 hf hu hw hv))
    (tri_nonneg hp.2.1 hf hw hv hu)) (tri_nonneg hp.2.1 hf hv hu hw)) (by norm_num)

lemma col5 (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (he : e ∈ P) (ht : a+b+c+d+e=s) : ![a,b,c,d,e] ∈ Dual.slice 5 P s := by
  constructor
  · intro i
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact he
  · rw [Fin.sum_univ_five]
    exact ht

end PentMix.Table.Five
