import PentagonTables
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Ring

/-! A triangle integral at the physical scale. The change of variables
includes the singular case, where planar volume vanishes. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table

def det (a b c : E) : ℝ :=
  (b 0-a 0)*(c 1-a 1) - (c 0-a 0)*(b 1-a 1)

def cell (a b c : E) : Set E := pt a b c '' S

lemma cell_compact (a b c : E) : IsCompact (cell a b c) :=
  compact_S.image (cont_pt _ _ _)

def lin (a b c : E) : E →ₗ[ℝ] E where
  toFun u := (u 0) • (b-a) + (u 1) • (c-a)
  map_add' u v := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' r u := by simp only [PiLp.smul_apply, RingHom.id_apply, smul_add,
    smul_eq_mul, mul_smul]

lemma pt_formula (a b c : E) : pt a b c = (fun x => x + a) ∘ lin a b c := by
  funext u
  change _ = (u 0) • (b-a) + (u 1) • (c-a) + a
  simp only [pt, sub_smul, one_smul, add_smul, smul_sub]
  abel

lemma det_lin (a b c : E) : LinearMap.det (lin a b c) = det a b c := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hr (x : E) (i : Fin 2) : e.toBasis.repr x i = x i := by
    change e.toBasis.equivFun x i = _
    rw [OrthonormalBasis.coe_toBasis_repr]
    exact EuclideanSpace.basisFun_repr _ _ _ _
  rw [← LinearMap.det_toMatrix e.toBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, hr, OrthonormalBasis.coe_toBasis]
  simp [e, EuclideanSpace.basisFun_apply, lin, det]

theorem volume_pt_image (a b c : E) (U : Set E) :
    volume (pt a b c '' U) = ENNReal.ofReal |det a b c| * volume U := by
  rw [pt_formula, image_comp, image_add_right, measure_preimage_add_right,
    Measure.addHaar_image_linearMap, det_lin]

theorem restrict_cell (a b c : E) :
    volume.restrict (cell a b c) =
      ENNReal.ofReal |det a b c| • ((volume.restrict S).map (pt a b c)) := by
  ext U hU
  rw [Measure.restrict_apply hU, cell, ← image_preimage_inter, volume_pt_image,
    Measure.smul_apply, smul_eq_mul, Measure.map_apply (cont_pt _ _ _).measurable hU,
    Measure.restrict_apply ((cont_pt _ _ _).measurable hU)]

theorem integral_cell (f : C(E, ℝ)) (a b c : E) :
    (∫ x in cell a b c, f x) = |det a b c| * tri f a b c := by
  rw [restrict_cell, integral_smul_measure, integral_map
    (cont_pt _ _ _).measurable.aemeasurable (map_continuous f).aestronglyMeasurable,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, tri]

end PentMix.Table
