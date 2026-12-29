import SkipNormalize
import Mathlib.Topology.Maps.Proper.Basic

/-! A common compact parameter space for all sample tuples. The moment
and continuous test integral are evaluated by the ordered fan. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Skip
open Local Normalize

abbrev Par := ℝ × ℝ × ℝ × ℝ
abbrev Weight := ↥(stdSimplex ℝ (Fin 5))

def Valid (z : Par) := Shape z.1 z.2.1 z.2.2.1 z.2.2.2
def body (z : Par) := core z.1 z.2.1 z.2.2.1 z.2.2.2

def va (_ : Par) := xy 0 0
def vb (z : Par) := xy z.1 (-z.2.2.1)
def vc (_ : Par) := xy 1 0
def vd (_ : Par) := xy 0 1
def ve (z : Par) := xy (-z.2.2.2) z.2.1

def node (q : Par) : Fin 5 → E := ![va q,vb q,vc q,vd q,ve q]

def pick (q : Par) (w : Weight) : E := ∑ i, w.val i • node q i

lemma range_node (q : Par) : range (node q) = {va q,vb q,vc q,vd q,ve q} := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [node]
  · simp only [mem_insert_iff,mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩

lemma range_pick (q : Par) : range (pick q) = body q := by
  let A : (Fin 5 → ℝ) →ₗ[ℝ] E := {
    toFun := fun w => ∑ i, w i • node q i
    map_add' := by intro u v; simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := by intro t w; simp only [Pi.smul_apply, RingHom.id_apply,smul_eq_mul,
      mul_smul, Finset.smul_sum] }
  have he : range (pick q) = A '' (stdSimplex ℝ (Fin 5)) := by
    ext x
    constructor
    · rintro ⟨w,rfl⟩; exact ⟨w.val,w.property,rfl⟩
    · rintro ⟨w,hw,rfl⟩; exact ⟨⟨w,hw⟩,rfl⟩
  have hv : (A ∘ (fun i j : Fin 5 => if i = j then (1:ℝ) else 0)) = node q := by
    funext i
    change (∑ j, (if i = j then (1:ℝ) else 0) • node q j) = _
    simp [ite_smul]
  rw [he,← convexHull_basis_eq_stdSimplex,LinearMap.image_convexHull,← Set.range_comp,hv,range_node]
  rfl

lemma cont_xy {X : Type} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun q => xy (f q) (g q)) := by
  have he (u v : ℝ) : xy u v =
      u • (EuclideanSpace.single 0 (1:ℝ) : E) + v • (EuclideanSpace.single 1 (1:ℝ) : E) := by
    ext i
    fin_cases i <;> simp [xy]
  simp_rw [he]
  fun_prop

lemma cont_va : Continuous va := continuous_const
lemma cont_vb : Continuous vb := cont_xy (by fun_prop) (by fun_prop)
lemma cont_vc : Continuous vc := continuous_const
lemma cont_vd : Continuous vd := continuous_const
lemma cont_ve : Continuous ve := cont_xy (by fun_prop) (by fun_prop)

lemma cont_node (i : Fin 5) : Continuous (fun q => node q i) := by
  fin_cases i
  · exact cont_va
  · exact cont_vb
  · exact cont_vc
  · exact cont_vd
  · exact cont_ve

lemma cont_pick {X : Type} [TopologicalSpace X] {u : X → Par} {v : X → Weight}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun x => pick (u x) (v x)) := by
  unfold pick
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_subtype_val.comp hv)).smul ((cont_node i).comp hu)

def integral (f : C(E,ℝ)) (q : Par) : ℝ :=
  det (va q) (vb q) (vc q) * tri f (va q) (vb q) (vc q) +
  det (va q) (vc q) (vd q) * tri f (va q) (vc q) (vd q) +
  det (va q) (vd q) (ve q) * tri f (va q) (vd q) (ve q)

lemma integral_eq {q : Par} (h : Valid q) (f : C(E,ℝ)) :
    integral f q = ∫ x in body q, f x := by
  unfold Valid at h
  exact (h.ccw.cycle.integral_fan h.ccw.isPentagon f).symm

lemma cont_integral (f : C(E,ℝ)) : Continuous (integral f) := by
  have ht {a b c : Par → E} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
      Continuous (fun q => det (a q) (b q) (c q) * tri f (a q) (b q) (c q)) := by
    apply Continuous.mul
    · unfold det
      fun_prop
    · apply continuous_parametric_integral_of_continuous
        (f := fun q x => f (pt (a q) (b q) (c q) x)) _ compact_S
      apply (map_continuous f).comp
      unfold pt
      fun_prop
  exact ((ht cont_va cont_vb cont_vc).add (ht cont_va cont_vc cont_vd)).add
    (ht cont_va cont_vd cont_ve)

def mean (z : Par) : E :=
  let w := max 1 (1+z.2.2.1+z.2.2.2)
  (1/3:ℝ) • (va z + blend (vb z) (vd z) (z.2.2.1/w) + blend (ve z) (vc z) (z.2.2.2/w))

lemma cont_mean : Continuous mean := by
  let w (z : Par) := max 1 (1+z.2.2.1+z.2.2.2)
  have hw : Continuous w := by unfold w; fun_prop
  have hn (z : Par) : w z ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  have h₁ := (show Continuous (fun z : Par => z.2.2.1) by fun_prop).div hw hn
  have h₂ := (show Continuous (fun z : Par => z.2.2.2) by fun_prop).div hw hn
  have hb (f g : Par → E) (a : Par → ℝ) (hf : Continuous f) (hg : Continuous g)
      (ha : Continuous a) : Continuous (fun z => blend (f z) (g z) (a z)) :=
    (ha.smul hf).add ((continuous_const.sub ha).smul hg)
  exact (continuous_const (y := (1/3:ℝ))).smul ((cont_va.add (hb _ _ _ cont_vb cont_vd h₁)).add
    (hb _ _ _ cont_ve cont_vc h₂))

lemma mean_eq {z : Par} (h : Valid z) : mean z = centroid (body z) := by
  unfold Valid at h
  have he := h.ccw.cycle.fan_sum h.ccw.isPentagon
  change va z + fanLeft (va z) (vb z) (vc z) (vd z) (ve z) +
    fanRight (va z) (vb z) (vc z) (vd z) (ve z) = 3 • centroid (body z) at he
  have h₁ : det (va z) (vb z) (vc z) = z.2.2.1 := by unfold va vb vc; rw [dxy];ring
  have h₂ : det (va z) (vc z) (vd z) = 1 := by unfold va vc vd; rw [dxy];ring
  have h₃ : det (va z) (vd z) (ve z) = z.2.2.2 := by unfold va vd ve; rw [dxy];ring
  simp only [fanLeft,fanRight,twice,h₁,h₂,h₃,add_comm z.2.2.1 (1:ℝ)] at he
  unfold mean
  simp only [max_eq_right (show 1 ≤ 1+z.2.2.1+z.2.2.2 by linarith only [h.p0,h.q0])]
  rw [he,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num

end PentMix.Table.Skip
