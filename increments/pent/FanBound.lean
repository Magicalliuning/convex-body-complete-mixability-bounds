import PentagonMean
import Mathlib.Tactic.LinearCombination

/- For the incidence of a vertex in the three triangles of a fan,
the ear is the minimum possible value. -/
noncomputable section
open Set
namespace PentMix.Table.Five
variable {P : Set E} {a b c d e : E}

structure Centered (P : Set E) (a b c d e : E) : Prop extends Cycle P a b c d e where
  sum : a+b+c+d+e=5 • centroid P

lemma Centered.next (h : Centered P a b c d e) : Centered P b c d e a :=
  ⟨h.toCycle.next,by rw [← h.sum]; abel⟩

def score (a b c d e : E) (A B C D E₀ : ℝ) :=
  det a b c*(A+B+C)+det a c d*(A+C+D)+det a d e*(A+D+E₀)

lemma Centered.coord (h : Centered P a b c d e) (hp : IsPentagon P) (i : Fin 2) :
    5 * score a b c d e (a i) (b i) (c i) (d i) (e i) =
      3 * twice a b c d e * (a i+b i+c i+d i+e i) := by
  have he := congrArg (fun z : E => z i) h.sum
  rw [← Nat.cast_smul_eq_nsmul ℝ] at he
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat] at he
  rw [he]
  unfold score
  linarith only [h.mean hp i]

lemma Centered.affine (h : Centered P a b c d e) (hp : IsPentagon P) (x y : E) :
    5 * score a b c d e (det x y a) (det x y b) (det x y c) (det x y d) (det x y e) =
      3 * twice a b c d e * (det x y a+det x y b+det x y c+det x y d+det x y e) := by
  have h₀ := h.coord hp 0
  have h₁ := h.coord hp 1
  unfold score twice at *
  simp only [det] at h₀ h₁ ⊢
  linear_combination (y 0-x 0)*h₁ - (y 1-x 1)*h₀

lemma Centered.ear (h : Centered P a b c d e) (hp : IsPentagon P) :
    5 * det a b c < 3 * twice a b c d e := by
  have hg := h.affine hp a c
  rw [show det a c a = 0 by simp [det],show det a c c = 0 by simp [det],
    det_last_swap a b c] at hg
  by_contra! he
  unfold score at hg
  unfold twice at he hg
  have hd : 5*(det a c d + det a d e) < 3*(det a b c + det a c d + det a d e) := by
    linarith only [h.abc,h.acd,h.ade,he]
  linarith only [hg, mul_le_mul_of_nonneg_right he h.abc.le,
    mul_lt_mul_of_pos_right hd h.acd, mul_lt_mul_of_pos_right hd h.ace,
    mul_pos h.acd h.ace]

end PentMix.Table.Five

noncomputable section
namespace PentMix.Table.Five
variable {P : Set E} {a b c d e : E} {A B C D F : ℝ}

lemma rot (a b c : E) : det c a b = det a b c :=
  (det_next b c a).trans (det_next a b c)

lemma width_rot (a b c d e : E) : twice b c d e a = twice a b c d e := by
  unfold twice det
  ring

lemma flip (a b c d : E) : det a b c + det a c d = det a b d + det b c d := by
  unfold det
  ring

lemma gain (a b c d e : E) (A B C D F : ℝ) :
    score a b c d e A B C D F - score d e a b c D F A B C =
    det c d b*A+det d a b*C+det a c b*D-det a c d*B := by
  unfold score
  rw [rot b c d,rot a b d,det_last_swap a b c,det_next a d e,det_next b c d]
  linear_combination (A+B+C+D)*flip a b c d

lemma gain' (a b c d e : E) (A B C D F : ℝ) :
    score a b c d e A B C D F - score c d e a b C D F A B =
    det c d e*A+det d a e*C+det a c e*D-det a c d*F := by
  unfold score
  rw [det_swap a d e,rot a b c,det_next a c e]
  linear_combination (A+C+D+F)*flip a c d e

lemma Centered.estimate (h : Centered P a b c d e) (hp : IsPentagon P)
    (hb : score d e a b c D F A B C ≤ score a b c d e A B C D F)
    (he : score c d e a b C D F A B ≤ score a b c d e A B C D F)
    (hs : 0 ≤ A+B+C+D+F) : 0 ≤ score a b c d e A B C D F := by
  have hu := h.ear hp
  have hv := h.next.next.next.ear hp
  rw [det_next a d e,width_rot,width_rot,width_rot] at hv
  have hb' := sub_nonneg.mpr hb
  have he' := sub_nonneg.mpr he
  rw [gain] at hb'
  rw [gain'] at he'
  have ha := h.affine hp c d
  have hc := h.affine hp d a
  have hd := h.affine hp a c
  simp only [show det c d c = 0 by simp [det],show det c d d = 0 by simp [det],
    show det d a a = 0 by simp [det],show det d a d = 0 by simp [det],
    show det a c a = 0 by simp [det],show det a c c = 0 by simp [det],
    det_next a c d,rot a c d] at ha hc hd
  apply nonneg_of_mul_nonneg_right _ (show 0 < 5 * det a c d from by linarith only [h.acd])
  have hx := mul_nonneg (sub_nonneg.mpr hu.le) hb'
  have hy := mul_nonneg (sub_nonneg.mpr hv.le) he'
  have hz := mul_nonneg (mul_pos (mul_pos (show (0:ℝ)<3 by norm_num) h.twice_pos) h.acd).le hs
  simp only [score,twice] at ha hc hd hx hy hz ⊢
  linarith only [hx,hy,hz,congrArg (A * ·) ha,congrArg (C * ·) hc,congrArg (D * ·) hd]

end PentMix.Table.Five
