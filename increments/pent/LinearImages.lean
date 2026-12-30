import MarginFloor

/-! Linear images of a fixed list. All determinant and signed-score
identities include singular maps. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Vary
open Normalize

abbrev End2 := E →ₗ[ℝ] E

def atList (p : Corners) : End2 →ₗ[ℝ] Corners where
  toFun L := fun i => L (p i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma atList_eval (p : Corners) (L : End2) (i : Fin 5) : atList p L i = L (p i) := rfl

def jac (L : End2) := det 0 (L (xy 1 0)) (L (xy 0 1))
def pull (L : End2) (F : C(E,ℝ)) : C(E,ℝ) :=
  ⟨fun x => F (L x), F.continuous.comp L.continuous_of_finiteDimensional⟩

lemma as_frame (L : End2) (x : E) :
    frame 0 (L (xy 1 0)) (L (xy 0 1)) x = L x := by
  have he : x 0 • xy 1 0 + x 1 • xy 0 1 = x := by
    ext i
    fin_cases i <;> simp [xy]
  unfold frame
  rw [zero_add,← map_smul,← map_smul,← map_add,he]

lemma image_det (L : End2) (x y z : E) : det (L x) (L y) (L z) = jac L * det x y z := by
  simpa only [as_frame,jac] using frame_det 0 (L (xy 1 0)) (L (xy 0 1)) x y z

lemma image_twice (L : End2) (x y z w a : E) :
    twice (L x) (L y) (L z) (L w) (L a) = jac L * twice x y z w a := by
  simp only [twice,image_det,mul_add]

lemma image_tri (L : End2) (F : C(E,ℝ)) (x y z : E) :
    tri F (L x) (L y) (L z) = tri (pull L F) x y z := by
  have he (u : E) : pt (L x) (L y) (L z) u = L (pt x y z u) := by
    simp only [pt,map_add,map_smul]
  simp only [tri,he]
  rfl

lemma image_score (L : End2) (p : Corners) (F : C(E,ℝ)) :
    score F (atList p L) = jac L * score (pull L F) p := by
  simp only [score,piece,atList_eval,image_det,image_tri,mul_add,mul_assoc]

variable {p : Corners} {L : End2} {n : ℕ} {F : C(E,ℝ)} {d : ℝ}

lemma Margin.pull (h : Margin n F d) (L : End2) : Margin n (Vary.pull L F) d := by
  intro x hx
  exact h (fun i => L (x i)) (by rw [← map_sum,hx,map_zero])

lemma image_order (ho : ordered p) (hj : 0 < jac L) : ordered (atList p L) := by
  unfold ordered
  constructor <;> simp only [atList_eval,image_det] <;> apply mul_pos hj
  · exact ho.abc
  · exact ho.abd
  · exact ho.abe
  · exact ho.acd
  · exact ho.ace
  · exact ho.ade
  · exact ho.bcd
  · exact ho.bce
  · exact ho.bde
  · exact ho.cde

lemma image_mean (hj : jac L ≠ 0) (p : Corners) :
    Rim.mean (atList p L) = L (Rim.mean p) := by
  simp only [Rim.mean,atList_eval,fanLeft,fanRight,blend,image_twice,image_det,
    mul_div_mul_left _ _ hj,map_smul,map_add]

lemma centered_image (ho : ordered p) (hz : center p = 0) (hj : 0 < jac L) :
    atList p L ∈ family := by
  obtain ⟨hp,hc⟩ := valid_body ho
  refine ⟨atList p L,image_order ho hj,?_⟩
  funext i
  rw [adjusted,shiftBy,image_mean hj.ne',Rim.mean_eq hp hc,← center_eq hp hc,hz,map_zero,sub_zero]

lemma jac_pos_of_order (ho : ordered p) (h : ordered (atList p L)) : 0 < jac L := by
  have hs := h.abc
  rw [atList_eval,atList_eval,atList_eval,image_det] at hs
  exact pos_of_mul_pos_left hs ho.abc.le

lemma jac_comp (L M : End2) : jac (L.comp M) = jac L * jac M := by
  have he := image_det L 0 (M (xy 1 0)) (M (xy 0 1))
  rw [map_zero] at he
  exact he

lemma image_move (p : Corners) (M : End2) (t : ℝ) :
    atList p (LinearMap.id + t • M) = move p (atList p M) t := rfl

end PentMix.Table.Vary
