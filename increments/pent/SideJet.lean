import TriSubdivision
import StationaryEdges

/-! On a line the simplex average is a second divided difference. These
identities use only affine subdivision and survive repeated entries. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Vary

def along (a b : E) (t : ℝ) := (1-t) • a + t • b
def lineTri (F : C(E,ℝ)) (a b : E) (r s t : ℝ) :=
  tri F (along a b r) (along a b s) (along a b t)

lemma along_zero (a b : E) : along a b 0 = a := by simp [along]
lemma along_one (a b : E) : along a b 1 = b := by simp [along]

lemma line_cycle (F : C(E,ℝ)) (a b : E) (r s t : ℝ) :
    lineTri F a b s t r = lineTri F a b r s t :=
  (cycle_all F _ _ _).1

lemma line_swap (F : C(E,ℝ)) (a b : E) (r s t : ℝ) :
    lineTri F a b r t s = lineTri F a b r s t := reverse_all F _ _ _

lemma through_zero (F : C(E,ℝ)) (a b : E) (r s t : ℝ) :
    (t-s)*lineTri F a b r s t =
      -s * lineTri F a b r s 0 + t * lineTri F a b r 0 t := by
  by_cases h : t=s
  · subst t
    rw [line_swap F a b r 0 s]
    ring
  let u := -s/(t-s)
  have hu : (1-u) • along a b s + u • along a b t = along a b 0 := by
    ext i
    simp only [along,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,u]
    field_simp [sub_ne_zero.mpr h]
    ring
  have he := divide_side F (along a b r) (along a b s) (along a b t) u
  dsimp only at he
  rw [hu] at he
  change lineTri F a b r s t =
    u * lineTri F a b r s 0 + (1-u) * lineTri F a b r 0 t at he
  rw [he]
  unfold u
  field_simp [sub_ne_zero.mpr h]
  ring

def height (F : C(E,ℝ)) (a b : E) (t : ℝ) := t^2 * lineTri F a b 0 0 t
def slope (F : C(E,ℝ)) (a b : E) (t : ℝ) :=
  t * (lineTri F a b 0 0 t + lineTri F a b 0 t t)

lemma edge_jets {F : C(E,ℝ)} {a b : E} (he : EdgeZero F a b) :
    height F a b 0 = 0 ∧ slope F a b 0 = 0 ∧
    height F a b 1 = 0 ∧ slope F a b 1 = 0 := by
  simp [height,slope,lineTri,along_zero,along_one,he.1,he.2]

lemma line_first (F : C(E,ℝ)) (a b : E) (s t : ℝ) :
    (t-s)*lineTri F a b 0 s t =
      t*lineTri F a b 0 0 t - s*lineTri F a b 0 0 s := by
  rw [through_zero,line_swap F a b 0 0 s]
  ring

theorem line_repeated (F : C(E,ℝ)) (a b : E) (s t : ℝ) :
    (t-s)^2 * lineTri F a b s s t =
      height F a b t - height F a b s - (t-s)*slope F a b s := by
  have h := through_zero F a b s s t
  rw [line_cycle F a b 0 s s,line_swap F a b s t 0,line_cycle F a b 0 s t] at h
  unfold height slope
  linear_combination (t-s)*h + t*line_first F a b s t

theorem line_distinct (F : C(E,ℝ)) (a b : E) (r s t : ℝ) :
    (s-r)*(t-s)*(t-r) * lineTri F a b r s t =
      (t-s)*height F a b r - (t-r)*height F a b s + (s-r)*height F a b t := by
  have h := through_zero F a b s r t
  rw [line_swap F a b s t r,line_cycle F a b r s t,
    line_swap F a b s 0 r,line_cycle F a b r s 0,
    line_swap F a b s t 0,line_cycle F a b 0 s t] at h
  rw [line_cycle F a b 0 r s] at h
  unfold height
  linear_combination (s-r)*(t-s)*h - r*(t-s)*line_first F a b r s +
    t*(s-r)*line_first F a b s t

end PentMix.Table.Vary
