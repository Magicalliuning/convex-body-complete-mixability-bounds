import TwinBalance
import BevelAll

/- General pentagons obtained by cutting the corner of a square at
different fractions on the two sides. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Skew
open Normalize
variable {R P Q : ℝ} {x : E}

def beveled (R P Q : ℝ) :=
  hull5 O (B R) (C R P) (D R Q) (E₀ R)

structure Size (R P Q : ℝ) : Prop where
  p0 : 0 < P
  q0 : 0 < Q
  p1 : P < R
  q1 : Q < R

lemma Size.r0 (h : Size R P Q) : 0 < R := h.p0.trans h.p1

lemma Size.order (h : Size R P Q) : CCW O (B R) (C R P) (D R Q) (E₀ R) := by
  have hp := mul_pos h.r0 h.p0
  have hq := mul_pos h.r0 h.q0
  have hr := mul_pos h.r0 h.r0
  have hd := mul_lt_mul h.p1 h.q1.le h.q0 h.r0.le
  have hx := mul_pos (sub_pos.mpr h.p1) h.q0
  have hy := mul_pos (sub_pos.mpr h.q1) h.p0
  constructor <;> simp only [O,B,C,D,E₀,det,x0,x1] <;>
    linarith only [hp,hq,hr,hd,hx,hy]

lemma Size.pent (h : Size R P Q) : IsPentagon (beveled R P Q) := h.order.isPentagon

lemma Size.mem (h : Size R P Q) (h₁ : 0 ≤ x 0) (h₂ : 0 ≤ x 1)
    (h₃ : x 0 ≤ R) (h₄ : x 1 ≤ R)
    (h₅ : 0 ≤ R^2-P*Q-(R-P)*x 0-(R-Q)*x 1) : x ∈ beveled R P Q := by
  have hk := h.order.cycle
  have tri {a b : E} (ha : a ∈ beveled R P Q) (hb : b ∈ beveled R P Q)
      (hd : 0 < det O a b) (ht : 0 ≤ det a b x ∧ 0 ≤ det b O x ∧ 0 ≤ det O a x) :
      x ∈ beveled R P Q :=
    LocalAreas.subset_triangle h.pent.2.1 hk.mem ha hb ((cell_pos hd).mpr ht)
  rcases le_total (R*x 1) (P*x 0) with h₆|h₆
  · apply tri hk.next.mem hk.next.next.mem hk.abc
    simp only [O,B,C,det,x0,x1]
    refine ⟨?_,?_,?_⟩ <;> linarith only [h₆,mul_nonneg h.r0.le h₂,
      mul_le_mul_of_nonneg_left h₃ h.p0.le]
  rcases le_total (R*x 0) (Q*x 1) with h₇|h₇
  · apply tri hk.next.next.next.mem hk.next.next.next.next.mem hk.ade
    simp only [O,D,E₀,det,x0,x1]
    refine ⟨?_,?_,?_⟩ <;> linarith only [h₇,mul_nonneg h.r0.le h₁,
      mul_le_mul_of_nonneg_left h₄ h.q0.le]
  apply tri hk.next.next.mem hk.next.next.next.mem hk.acd
  simp only [O,C,D,det,x0,x1]
  refine ⟨?_,?_,?_⟩ <;> linarith only [h₅,h₆,h₇]

lemma scaled (h : Size R P Q) (ht : Published (beveled R P Q) 4) :
    Published (beveled 1 (P/R) (Q/R)) 4 := by
  have hd : det 0 (xy R⁻¹ 0) (xy 0 R⁻¹) ≠ 0 := by
    simp [det,xy,h.r0.ne']
  have hv (x y : ℝ) :
      frame 0 (xy R⁻¹ 0) (xy 0 R⁻¹) (xy x y) = xy (x*R⁻¹) (y*R⁻¹) := by
    rw [frame_xy]
    ext j
    fin_cases j <;> simp [xy]
  have hi := push ht hd 0
  unfold beveled O B C D E₀ at hi ⊢
  rw [frame_hull5] at hi
  simp only [hv,zero_mul,mul_inv_cancel₀ h.r0.ne'] at hi
  simpa only [div_eq_mul_inv] using hi

lemma exchange (h : Published (beveled 1 P Q) 4) :
    Published (beveled 1 Q P) 4 := by
  have hd : det 0 (xy 0 1) (xy 1 0) ≠ 0 := by norm_num [det,xy]
  have hv (x y : ℝ) :
      frame 0 (xy 0 1) (xy 1 0) (xy x y) = xy y x := by
    rw [frame_xy]
    ext j
    fin_cases j <;> simp [xy]
  have hi := push h hd 0
  unfold beveled O B C D E₀ at hi ⊢
  rw [frame_hull5] at hi
  simp only [hv] at hi
  have he : hull5 (xy 0 0) (xy 0 1) (xy P 1) (xy 1 Q) (xy 1 0) =
      hull5 (xy 0 0) (xy 1 0) (xy 1 Q) (xy P 1) (xy 0 1) := by
    unfold hull5
    congr 1
    ext z
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto
  rwa [he] at hi

end PentMix.Table.Param.Skew
