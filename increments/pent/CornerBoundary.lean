import CornerBasis

/-! A finite signed edge identity for polynomial row certificates. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Corner
open Normalize Vary Vary.Block SkewFiveFast Bi Birkhoff

abbrev Link := Fin 10 × Fin 10

def arrow (a b : Fin 10) (e : Link) : ℤ :=
  (if e = (a,b) then 1 else 0) - (if e = (b,a) then 1 else 0)

def outline (q : Face 10) (e : Link) :=
  arrow q.1 q.2.1 e + arrow q.2.1 q.2.2 e + arrow q.2.2 q.1 e

def rim (e : Link) := arrow 0 1 e + arrow 1 2 e + arrow 2 3 e + arrow 3 4 e + arrow 4 0 e

def fee (s : Shape) (G : E → E → ℝ) (e : Link) := G (nodes s e.1) (nodes s e.2)

lemma arrow_sum (s : Shape) {G : E → E → ℝ} (hg : PathLaw G) (a b : Fin 10) :
    ∑ e, (arrow a b e : ℝ) * fee s G e = 2 * G (nodes s a) (nodes s b) := by
  simp only [arrow,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,apply_ite Int.cast,
    Int.cast_one,Int.cast_zero,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',Finset.mem_univ,
    if_true,fee]
  rw [hg.1 (nodes s a) (nodes s b)]
  ring

lemma outline_sum (s : Shape) {G : E → E → ℝ} (hg : PathLaw G) (q : Face 10) :
    ∑ e, (outline q e : ℝ)*fee s G e = 2*cycleSum (nodes s) q G := by
  simp only [outline,Int.cast_add,add_mul,Finset.sum_add_distrib,arrow_sum s hg,
    cycleSum,circulation,mul_add]

lemma rim_sum (s : Shape) {G : E → E → ℝ} (hg : PathLaw G) :
    ∑ e, (rim e : ℝ)*fee s G e =
      2*boundary G (corners s 0) (corners s 1) (corners s 2) (corners s 3) (corners s 4) := by
  simp only [rim,Int.cast_add,add_mul,Finset.sum_add_distrib,arrow_sum s hg,boundary,mul_add]
  rfl

def scaledPoly (z : ℤ) (p : Poly) : Poly := if z = 0 then [] else p.map (scale z)

lemma scaled_eval (x y : ℝ) (z : ℤ) (p : Poly) :
    val x y (scaledPoly z p) = (z:ℝ)*val x y p := by
  unfold scaledPoly
  split
  · next h => simp [h,val]
  · exact BiFast.val_map_scale _ _ _ _

variable {K : ℕ}

def balance (T : Fin K → Face 10) (c : Fin K → Poly) (e : Link) :=
  sumPoly (List.ofFn fun k => scaledPoly (outline (T k) e) (c k))

def Balanced (T : Fin K → Face 10) (c : Fin K → Poly) (a : Poly) : Prop :=
  ∀ i j : Fin 10, Bi.eq (balance T c (i,j)) (scaledPoly (rim (i,j)) a) = true

lemma balance_eval (T : Fin K → Face 10) (c : Fin K → Poly) (a : Poly)
    (h : Balanced T c a) (x y : ℝ) (e : Link) :
    ∑ k, (outline (T k) e : ℝ)*val x y (c k) = (rim e:ℝ)*val x y a := by
  rcases e with ⟨i,j⟩
  have he := Bi.verified _ _ (h i j) x y
  simpa only [balance,val_sum_ofFn,scaled_eval] using he

theorem boundary_from_balance (s : Shape) (T : Fin K → Face 10) (c : Fin K → Poly) (a : Poly)
    (h : Balanced T c a) (x y : ℝ) (G : E → E → ℝ) (hg : PathLaw G) :
    ∑ k, val x y (c k) * cycleSum (nodes s) (T k) G =
      val x y a * boundary G (corners s 0) (corners s 1) (corners s 2) (corners s 3) (corners s 4) := by
  have hb : ∑ k, val x y (c k) * ∑ e, (outline (T k) e:ℝ) * fee s G e =
      val x y a * ∑ e, (rim e:ℝ)*fee s G e := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    calc
      _ = (∑ k, (outline (T k) e:ℝ)*val x y (c k))*fee s G e := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [balance_eval T c a h x y e]; ring
  simp only [outline_sum s hg,rim_sum s hg] at hb
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (2:ℝ) (val x y a),fun k => mul_left_comm (2:ℝ) (val x y (c k))]
  exact hb

end PentMix.Table.Param.Corner
