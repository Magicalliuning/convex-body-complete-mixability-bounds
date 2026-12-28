import PentagonArea
import Mathlib.Tactic.FieldSimp

/-! Barycentric membership and null lines for oriented triangles. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table

lemma det_next (a b c : E) : det b c a = det a b c := by unfold det; ring
lemma det_swap (a b c : E) : det b a c = -det a b c := by unfold det; ring

lemma det_split (a b c x : E) :
    det b c x + det c a x + det a b x = det a b c := by
  unfold det
  ring

lemma det_coords (a b c x : E) (i : Fin 2) :
    det b c x * a i + det c a x * b i + det a b x * c i = det a b c * x i := by
  fin_cases i <;> simp [det] <;> ring

lemma det_center (a b c x : E) :
    det b c x * (a 0 - x 0) + det c a x * (b 0 - x 0) + det a b x * (c 0 - x 0) = 0 := by
  unfold det
  ring

lemma mem_cell {a b c x : E} (hd : det a b c ≠ 0) :
    x ∈ cell a b c ↔ 0 ≤ det b c x / det a b c ∧ 0 ≤ det c a x / det a b c ∧
      0 ≤ det a b x / det a b c := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    have ha : det b c (pt a b c u) = (1 - (u 0 + u 1)) * det a b c := by
      simp only [det, pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hb : det c a (pt a b c u) = u 0 * det a b c := by
      simp only [det, pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hc : det a b (pt a b c u) = u 1 * det a b c := by
      simp only [det, pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [ha,hb,hc,mul_div_cancel_right₀ _ hd,mul_div_cancel_right₀ _ hd,
      mul_div_cancel_right₀ _ hd]
    exact ⟨sub_nonneg.mpr hu.2.2,hu.1,hu.2.1⟩
  · rintro ⟨ha,hb,hc⟩
    let u : E := WithLp.toLp 2 ![det c a x / det a b c, det a b x / det a b c]
    have hs : 1 - (u 0 + u 1) = det b c x / det a b c := by
      change 1 - (det c a x / det a b c + det a b x / det a b c) = _
      field_simp
      linarith only [det_split a b c x]
    refine ⟨u, ⟨hb,hc, sub_nonneg.mp (hs.symm ▸ ha : 0 ≤ 1 - (u 0 + u 1))⟩, ?_⟩
    ext i
    simp only [pt, hs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change det b c x / det a b c * a i + det c a x / det a b c * b i +
      det a b x / det a b c * c i = x i
    field_simp
    linarith only [det_coords a b c x i]

lemma ae_ne_linear (l : E →ₗ[ℝ] ℝ) (a b : E) (h : l (b-a) ≠ 0) :
    ∀ᵐ x ∂(volume : Measure E), l (x-a) ≠ 0 := by
  have hk : LinearMap.ker l ≠ ⊤ := by
    intro he
    apply h
    rw [← LinearMap.mem_ker, he]
    trivial
  rw [ae_iff]
  have he : {x | ¬ l (x-a) ≠ 0} = (fun x => x + -a) ⁻¹' (↑(LinearMap.ker l) : Set E) := by
    ext x
    simp [sub_eq_add_neg]
  rw [he, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume _ hk

def lineFn (a b : E) : E →ₗ[ℝ] ℝ where
  toFun u := (b 0-a 0) * u 1 - u 0 * (b 1-a 1)
  map_add' u v := by simp only [PiLp.add_apply]; ring
  map_smul' r u := by simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; ring

lemma ae_det_ne {a b c : E} (hd : det a b c ≠ 0) :
    ∀ᵐ x ∂(volume : Measure E), det a b x ≠ 0 := by
  have he (x : E) : lineFn a b (x-a) = det a b x := by
    simp [lineFn,det]
  have h := ae_ne_linear (lineFn a b) a c (by rw [he]; exact hd)
  exact h.mono (fun x hx => by rwa [he] at hx)

lemma ae_coord_ne (a : E) : ∀ᵐ x ∂(volume : Measure E), a 0 - x 0 ≠ 0 := by
  let l : E →ₗ[ℝ] ℝ := {
    toFun := fun u => u 0
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have h := ae_ne_linear l a (a + EuclideanSpace.single 0 1) (by
    rw [add_sub_cancel_left]
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 ≠ 0
    simp)
  exact h.mono fun x hx => sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp
    (show x 0 - a 0 ≠ 0 from hx)))

end PentMix.Table
