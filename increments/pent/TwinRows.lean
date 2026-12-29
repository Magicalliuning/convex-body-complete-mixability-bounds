import TwinDual
noncomputable section
namespace PentMix.Table.Twin
variable {P : Set E} {s t : E} {v : Fin 3 → E} {h : C(E,ℝ)}
lemma four_sum (w : Fin 4 → E) (i j k l : Fin 4)
    (h₁ : i ≠ j) (h₂ : i ≠ k) (h₃ : i ≠ l) (h₄ : j ≠ k) (h₅ : j ≠ l)
    (h₆ : k ≠ l) : w i+w j+w k+w l = ∑ u, w u := by
  let f : Fin 4 → Fin 4 := ![i,j,k,l]
  have hin : Function.Injective f := by
    intro a b he
    fin_cases a <;> fin_cases b <;> simp_all [f]
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin)
  have hs := Equiv.sum_comp e w
  rw [Fin.sum_univ_four] at hs
  exact hs

theorem Frame.can_allocate (hv : Frame P s v t) (ht : Admits P s h)
    {w : Fin 4 → E} (hw : w ∈ Dual.slice 4 P s) :
    Compatible (fun i => base h v (w i)) (fun i => ray h v t (w i)) := by
  intro i j k l h₁ h₂ h₃ h₄ h₅ h₆ u z
  have he := (four_sum w i j k l h₁ h₂ h₃ h₄ h₅ h₆).trans hw.2
  rcases u with ⟨r,a⟩
  rcases z with ⟨p,b⟩
  cases a <;> cases b <;> simp only [pairCost,Bool.false_eq_true,if_false,if_true]
  all_goals apply hv.couple ht (hw.1 _) (hw.1 _) (hw.1 _) (hw.1 _) _ r p
  all_goals rw [← he] <;> abel

end PentMix.Table.Twin
