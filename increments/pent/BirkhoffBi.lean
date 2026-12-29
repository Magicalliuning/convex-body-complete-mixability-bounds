import BirkhoffDual

/-! Kernel-checkable bivariate polynomial constructors for `Birkhoff.ScaledDS`
and `Birkhoff.Block`, so any `n × n` certificate matrix over `(x, y) ∈ [0, ∞)²`
is validated in a single `decide +kernel` call. -/
noncomputable section
namespace PentMix.Table.Param.Birkhoff
open PentMix.Table.Param PentMix.Table.Param.Bi

def sumPoly : List Poly → Poly := List.foldr plus []

lemma val_sumPoly (x y : ℝ) (l : List Poly) :
    val x y (sumPoly l) = (l.map (val x y)).sum := by
  induction l with
  | nil => simp [sumPoly, val]
  | cons a l ih =>
    simpa [sumPoly, plus_apply] using congrArg (val x y a + ·) ih

lemma val_sum_ofFn {n : ℕ} (x y : ℝ) (f : Fin n → Poly) :
    val x y (sumPoly (List.ofFn f)) = ∑ i : Fin n, val x y (f i) := by
  rw [val_sumPoly, List.map_ofFn, List.sum_ofFn]
  rfl

lemma scaledDS_of_bi {n : ℕ} {M : Fin n → Fin n → Poly} {T : Poly} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hnn : ∀ i j, nn (M i j) = true)
    (hrow : ∀ i, Bi.eq (sumPoly (List.ofFn (M i))) T = true)
    (hcol : ∀ j, Bi.eq (sumPoly (List.ofFn fun i => M i j)) T = true) :
    ScaledDS (fun i j => val x y (M i j)) (val x y T) := by
  refine ⟨fun i j => Bi.nonneg _ (hnn i j) hx hy, ?_, ?_⟩
  · intro i
    rw [← val_sum_ofFn]
    exact Bi.verified _ _ (hrow i) x y
  · intro j
    rw [← val_sum_ofFn]
    exact Bi.verified _ _ (hcol j) x y

lemma block_of_bi {P : Set E} {s : E} {n : ℕ}
    {X Y Z : Fin n → E}
    {D B M : Fin n → Fin n → Poly} {T : Poly} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : X ∈ Dual.slice n P s)
    (hY : Y ∈ Dual.slice n P s)
    (hZ : Z ∈ Dual.slice n P s)
    (hdet : ∀ i j, det (X i) (Y i) (Z j) = val x y (D i j))
    (hprod : ∀ i j, Bi.eq (times (D i j) (B i j)) (M i j) = true)
    (hnn : ∀ i j, nn (M i j) = true)
    (hrow : ∀ i, Bi.eq (sumPoly (List.ofFn (M i))) T = true)
    (hcol : ∀ j, Bi.eq (sumPoly (List.ofFn fun i => M i j)) T = true) :
    Block P s n X Y Z (fun i j => val x y (B i j)) (fun i j => val x y (M i j)) := by
  refine ⟨hX, hY, hZ, ?_, val x y T, scaledDS_of_bi hx hy hnn hrow hcol⟩
  intro i j
  rw [hdet i j]
  exact Bi.product _ _ _ (hprod i j) x y

end PentMix.Table.Param.Birkhoff
