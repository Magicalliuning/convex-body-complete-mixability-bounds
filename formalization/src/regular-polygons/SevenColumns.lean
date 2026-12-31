import Tables
import SevenNumbers

/-! Exact divided differences for every column of the six heptagon tables.
The only algebraic reduction is t³ = t² + 2t − 1. -/
noncomputable section
namespace RegularMix.Seven
open P5 (prim prim_zero tri)
open Slice (tri_eval zero_pair)
def G (f : ℝ → ℝ) (x : ℝ) := prim (prim f) x

private lemma inv_dO : (0-d)*((-4 + 3*t - t^2)/7) = 1 := by
  unfold d
  linear_combination ((1)/7) * cubic

private lemma inv_dg : (1-d)*(-2*t + t^2) = 1 := by
  unfold d
  linear_combination (-1) * cubic

private lemma inv_Og : ((1:ℝ)-0)*(1) = 1 := by
  ring

private lemma inv_aj : (j-a)*((8 - 6*t + 2*t^2)/7) = 1 := by
  unfold a j
  linear_combination ((1)/7) * cubic

private lemma inv_ac : (c-a)*(-1 - t + t^2) = 1 := by
  unfold a c
  linear_combination (t) * cubic

private lemma inv_jc : (c-j)*(-2*t + 2*t^2) = 1 := by
  unfold j c
  linear_combination (-1 + 2*t) * cubic

private lemma inv_ab : (b-a)*(t) = 1 := by
  unfold a b
  linear_combination (-1) * cubic

private lemma inv_jb : (b-j)*((12 + 6*t - 10*t^2)/13) = 1 := by
  unfold j b
  linear_combination ((-1 + 10*t)/13) * cubic

private lemma inv_de : (e-d)*(4 + t - 2*t^2) = 1 := by
  unfold d e
  linear_combination (-1 + 2*t) * cubic

private lemma inv_dj : (j-d)*((-20 - 6*t - 2*t^2)/41) = 1 := by
  unfold d j
  linear_combination ((-1)/41) * cubic

private lemma inv_ej : (j-e)*(-2*t + 2*t^2) = 1 := by
  unfold e j
  linear_combination (-1 + 2*t) * cubic

private lemma inv_cj : (j-c)*(2*t - 2*t^2) = 1 := by
  unfold c j
  linear_combination (-1 + 2*t) * cubic

private lemma inv_aO : (0-a)*(2 - t^2) = 1 := by
  unfold a
  linear_combination (1) * cubic

private lemma inv_dc : (c-d)*((-1 - t - 2*t^2)/7) = 1 := by
  unfold d c
  linear_combination ((-3 - 2*t)/7) * cubic

private lemma inv_ag : (1-a)*(t + t^2) = 1 := by
  unfold a
  linear_combination (-1) * cubic

private lemma inv_ae : (e-a)*(1 - 2*t + t^2) = 1 := by
  unfold a e
  linear_combination (2 - t) * cubic

private lemma inv_ec : (c-e)*(-t + t^2) = 1 := by
  unfold e c
  linear_combination (-1 + 2*t) * cubic

private lemma inv_ce : (e-c)*(t - t^2) = 1 := by
  unfold c e
  linear_combination (-1 + 2*t) * cubic

private lemma inv_jg : (1-j)*((40 + 6*t - 18*t^2)/13) = 1 := by
  unfold j
  linear_combination ((27)/13) * cubic

private lemma inv_Ob : (b-0)*((3 + 3*t - t^2)/7) = 1 := by
  unfold b
  linear_combination ((-4 + t)/7) * cubic

private lemma inv_db : (b-d)*((-9 - 2*t + 3*t^2)/7) = 1 := by
  unfold d b
  linear_combination ((2 - 3*t)/7) * cubic

private lemma eval_dOg {f : ℝ → ℝ} (hf : Continuous f) :
    tri f d 0 1 = (-2*t + t^2)*G f 1 + ((-4 + 17*t - 8*t^2)/7)*G f d := by
  unfold G
  rw [tri_eval hf inv_dO inv_dg inv_Og, prim_zero]
  linear_combination (((4 - t)/7)*prim (prim f) d + ((-4 + t)/7)*prim (prim f) 1) * cubic

private lemma eval_ajc {f : ℝ → ℝ} (hf : Continuous f) :
    tri f a j c = ((-2 - 16*t + 10*t^2)/7)*G f a + ((-12 + 44*t - 24*t^2)/7)*G f j + (2 - 4*t + 2*t^2)*G f c := by
  unfold G
  rw [tri_eval hf inv_aj inv_ac inv_jc]
  linear_combination (((-6 + 2*t)/7)*prim (prim f) a + ((12 - 4*t)/7)*prim (prim f) j + ((-6 + 2*t)/7)*prim (prim f) c) * cubic

private lemma eval_ajb {f : ℝ → ℝ} (hf : Continuous f) :
    tri f a j b = ((-2 + 12*t - 4*t^2)/7)*G f a + ((10 - 8*t - 4*t^2)/13)*G f b + ((-44 - 100*t + 80*t^2)/91)*G f j := by
  unfold G
  rw [tri_eval hf inv_aj inv_ab inv_jb]
  linear_combination (((2)/7)*prim (prim f) a + ((-52 + 20*t)/91)*prim (prim f) j + ((26 - 20*t)/91)*prim (prim f) b) * cubic

private lemma eval_dej {f : ℝ → ℝ} (hf : Continuous f) :
    tri f d e j = (2)*G f e + ((12 + 20*t - 48*t^2)/41)*G f j + ((-94 - 20*t + 48*t^2)/41)*G f d := by
  unfold G
  rw [tri_eval hf inv_de inv_dj inv_ej]
  linear_combination (((14 + 4*t)/41)*prim (prim f) d + (-2 + 4*t)*prim (prim f) e + ((68 - 168*t)/41)*prim (prim f) j) * cubic

private lemma eval_acj {f : ℝ → ℝ} (hf : Continuous f) :
    tri f a c j = ((-2 - 16*t + 10*t^2)/7)*G f a + ((-12 + 44*t - 24*t^2)/7)*G f j + (2 - 4*t + 2*t^2)*G f c := by
  unfold G
  rw [tri_eval hf inv_ac inv_aj inv_cj]
  linear_combination (((-6 + 2*t)/7)*prim (prim f) a + (-2 + 2*t)*prim (prim f) c + ((20 - 16*t)/7)*prim (prim f) j) * cubic

private lemma eval_aOO {f : ℝ → ℝ} (hf : Continuous f) :
    tri f a 0 0 = (3 + t - t^2)*G f a := by
  unfold G
  have hx : a*(-2 + t^2) = 1 := by linear_combination inv_aO
  rw [zero_pair hf hx]
  linear_combination ((1 + t)*prim (prim f) a) * cubic

private lemma eval_djc {f : ℝ → ℝ} (hf : Continuous f) :
    tri f d j c = ((-12 - 20*t + 48*t^2)/41)*G f j + ((2 + 2*t - 10*t^2)/7)*G f c + ((2 + 58*t + 74*t^2)/287)*G f d := by
  unfold G
  rw [tri_eval hf inv_dj inv_dc inv_jc]
  linear_combination (((18 + 4*t)/287)*prim (prim f) d + ((12 + 4*t)/41)*prim (prim f) j + ((-102 - 32*t)/287)*prim (prim f) c) * cubic

private lemma eval_aOg {f : ℝ → ℝ} (hf : Continuous f) :
    tri f a 0 1 = (2 - t - 2*t^2)*G f a + (t + t^2)*G f 1 := by
  unfold G
  rw [tri_eval hf inv_aO inv_ag inv_Og, prim_zero]
  linear_combination ((-2 - t)*prim (prim f) a + (2 + t)*prim (prim f) 1) * cubic

private lemma eval_dOO {f : ℝ → ℝ} (hf : Continuous f) :
    tri f d 0 0 = ((3 - 5*t + 2*t^2)/7)*G f d := by
  unfold G
  have hx : d*((4 - 3*t + t^2)/7) = 1 := by linear_combination inv_dO
  rw [zero_pair hf hx]
  linear_combination (((-5 + t)/49)*prim (prim f) d) * cubic

private lemma eval_aec {f : ℝ → ℝ} (hf : Continuous f) :
    tri f a e c = (1 - 4*t + 2*t^2)*G f a + (-2 + 6*t - 3*t^2)*G f e + (1 - 2*t + t^2)*G f c := by
  unfold G
  rw [tri_eval hf inv_ae inv_ac inv_ec]
  linear_combination ((-2 + t)*prim (prim f) a + (2 - t)*prim (prim f) e) * cubic

private lemma eval_ace {f : ℝ → ℝ} (hf : Continuous f) :
    tri f a c e = (1 - 4*t + 2*t^2)*G f a + (-2 + 6*t - 3*t^2)*G f e + (1 - 2*t + t^2)*G f c := by
  unfold G
  rw [tri_eval hf inv_ac inv_ae inv_ce]
  linear_combination ((-2 + t)*prim (prim f) a + (-1 + t)*prim (prim f) c + (3 - 2*t)*prim (prim f) e) * cubic

private lemma eval_ajg {f : ℝ → ℝ} (hf : Continuous f) :
    tri f a j 1 = ((2 + 2*t + 4*t^2)/7)*G f a + ((30 - 2*t - 20*t^2)/13)*G f 1 + ((-236 - 12*t + 88*t^2)/91)*G f j := by
  unfold G
  rw [tri_eval hf inv_aj inv_ag inv_jg]
  linear_combination (((-2 + 2*t)/7)*prim (prim f) a + ((-84 + 36*t)/91)*prim (prim f) j + ((110 - 62*t)/91)*prim (prim f) 1) * cubic

private lemma eval_aOb {f : ℝ → ℝ} (hf : Continuous f) :
    tri f a 0 b = (1 - t^2)*G f a + ((1 + t + 2*t^2)/7)*G f b := by
  unfold G
  rw [tri_eval hf inv_aO inv_ab inv_Ob, prim_zero]
  linear_combination (-prim (prim f) a + ((5 + t)/7)*prim (prim f) b) * cubic

private lemma eval_djb {f : ℝ → ℝ} (hf : Continuous f) :
    tri f d j b = ((-116 - 32*t + 62*t^2)/91)*G f b +
      ((308 + 76*t - 248*t^2)/533)*G f j +
      ((200 + 60*t - 62*t^2)/287)*G f d := by
  unfold G
  rw [tri_eval hf inv_dj inv_db inv_jb]
  linear_combination (((-20 - 6*t)/287)*prim (prim f) d + ((-68 - 20*t)/533)*prim (prim f) j + ((736 + 218*t)/3731)*prim (prim f) b) * cubic

def block1 (f : ℝ → ℝ) :=
  tri f d 0 1 + tri f a j c + tri f a j b

lemma block1_eval {f : ℝ → ℝ} (hf : Continuous f) :
    block1 f = ((-4 - 4*t + 6*t^2)/7)*G f a +
      (-2*t + t^2)*G f 1 +
      ((10 - 8*t - 4*t^2)/13)*G f b +
      ((-200 + 472*t - 232*t^2)/91)*G f j +
      (2 - 4*t + 2*t^2)*G f c +
      ((-4 + 17*t - 8*t^2)/7)*G f d := by
  rw [block1, eval_dOg hf, eval_ajc hf, eval_ajb hf]
  ring

def block2 (f : ℝ → ℝ) :=
  tri f d e j + tri f a c j + tri f a 0 0

lemma block2_eval {f : ℝ → ℝ} (hf : Continuous f) :
    block2 f = ((19 - 9*t + 3*t^2)/7)*G f a +
      (2)*G f e +
      ((-408 + 1944*t - 1320*t^2)/287)*G f j +
      (2 - 4*t + 2*t^2)*G f c +
      ((-94 - 20*t + 48*t^2)/41)*G f d := by
  rw [block2, eval_dej hf, eval_acj hf, eval_aOO hf]
  ring

def block3 (f : ℝ → ℝ) :=
  tri f d j c + tri f a j b + tri f a 0 1

lemma block3_eval {f : ℝ → ℝ} (hf : Continuous f) :
    block3 f = ((12 + 5*t - 18*t^2)/7)*G f a +
      (t + t^2)*G f 1 +
      ((10 - 8*t - 4*t^2)/13)*G f b +
      ((-2896 - 5920*t + 7648*t^2)/3731)*G f j +
      ((2 + 2*t - 10*t^2)/7)*G f c +
      ((2 + 58*t + 74*t^2)/287)*G f d := by
  rw [block3, eval_djc hf, eval_ajb hf, eval_aOg hf]
  ring

def block4 (f : ℝ → ℝ) :=
  tri f d 0 0 + tri f a e c + tri f a c e

lemma block4_eval {f : ℝ → ℝ} (hf : Continuous f) :
    block4 f = (2 - 8*t + 4*t^2)*G f a +
      (-4 + 12*t - 6*t^2)*G f e +
      (2 - 4*t + 2*t^2)*G f c +
      ((3 - 5*t + 2*t^2)/7)*G f d := by
  rw [block4, eval_dOO hf, eval_aec hf, eval_ace hf]
  ring

def block5 (f : ℝ → ℝ) :=
  tri f d j c + tri f a j 1 + tri f a 0 b

lemma block5_eval {f : ℝ → ℝ} (hf : Continuous f) :
    block5 f = ((9 + 2*t - 3*t^2)/7)*G f a +
      ((30 - 2*t - 20*t^2)/13)*G f 1 +
      ((1 + t + 2*t^2)/7)*G f b +
      ((-10768 - 2312*t + 7976*t^2)/3731)*G f j +
      ((2 + 2*t - 10*t^2)/7)*G f c +
      ((2 + 58*t + 74*t^2)/287)*G f d := by
  rw [block5, eval_djc hf, eval_ajg hf, eval_aOb hf]
  ring

def block6 (f : ℝ → ℝ) :=
  tri f d j b + tri f a j c + tri f a 0 1

lemma block6_eval {f : ℝ → ℝ} (hf : Continuous f) :
    block6 f = ((12 - 23*t - 4*t^2)/7)*G f a +
      (t + t^2)*G f 1 +
      ((-116 - 32*t + 62*t^2)/91)*G f b +
      ((-4240 + 23984*t - 14528*t^2)/3731)*G f j +
      (2 - 4*t + 2*t^2)*G f c +
      ((200 + 60*t - 62*t^2)/287)*G f d := by
  rw [block6, eval_djb hf, eval_ajc hf, eval_aOg hf]
  ring

end RegularMix.Seven
end
