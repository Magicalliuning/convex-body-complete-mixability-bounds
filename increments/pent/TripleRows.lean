import PairAdvance
import RimFinite

/-! Signed pair replacement from two arrays of oriented edge values.
A tested column consists of two outputs and one input. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Replace
open Table

variable {P : Set E} {p : Fin 5 → E} {ι : Type} {r : ι → E} {g : E}

/-- The constant term is preserved by common barycentric interpolation. -/
lemma same_point {a b c : Fin 3 → E} (ha : a 0 + a 1 = a 2 + g)
    (hb : b 0 + b 1 = b 2 + g) (hc : c 0 + c 1 = c 2 + g) (u : R2) :
    pt (a 0) (b 0) (c 0) u + pt (a 1) (b 1) (c 1) u = pt (a 2) (b 2) (c 2) u + g := by
  have he : (1-(u 0+u 1)) • g + u 0 • g + u 1 • g = g := by
    rw [← add_smul,← add_smul,show 1-(u 0+u 1)+u 0+u 1=1 by abel,one_smul]
  have h₁ := congrArg (fun x : E => (1-(u 0+u 1)) • x) ha
  have h₂ := congrArg (fun x : E => u 0 • x) hb
  have h₃ := congrArg (fun x : E => u 1 • x) hc
  simp only [smul_add] at h₁ h₂ h₃
  unfold pt
  calc
    _ = ((1-(u 0+u 1)) • a 0 + (1-(u 0+u 1)) • a 1) +
      (u 0 • b 0 + u 0 • b 1) + (u 1 • c 0 + u 1 • c 1) := by abel
    _ = _ := by
      rw [h₁,h₂,h₃]
      conv_rhs => rhs; rw [← he]
      abel

lemma test_rows (hp : IsPentagon P) {f h : C(E, ℝ)}
    (ht : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x+y=forward P z → 0 ≤ f x + f y + h z)
    {a b c : Fin 3 → E} (ha : a ∈ relation P (forward P))
    (hb : b ∈ relation P (forward P)) (hc : c ∈ relation P (forward P)) :
    0 ≤ tri f (a 0) (b 0) (c 0) + tri f (a 1) (b 1) (c 1) + tri h (a 2) (b 2) (c 2) := by
  have hi (F : C(E, ℝ)) (i : Fin 3) :
      Integrable (fun u => F (pt (a i) (b i) (c i) u)) (volume.restrict S) :=
    (F.continuous.comp (cont_pt _ _ _)).continuousOn.integrableOn_compact compact_S
  have hi₀ : Integrable (fun u => f (pt (a 0) (b 0) (c 0) u) + f (pt (a 1) (b 1) (c 1) u))
      (volume.restrict S) := (hi f 0).add (hi f 1)
  unfold tri
  rw [← integral_add (hi f 0) (hi f 1),← integral_add hi₀ (hi h 2)]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) compact_S.measurableSet] with u hu
  have hm (i : Fin 3) := pt_mem hp.2.1 (ha.1 i) (hb.1 i) (hc.1 i) hu
  exact ht _ (hm 0) _ (hm 1) _ (hm 2) (same_point ha.2 hb.2 hc.2 u)

structure Arc (r : ι → E) (G : ι → ι → ℝ) : Prop where
  skew : ∀ x y, G y x = -G x y
  flat : ∀ x y z, det (r x) (r y) (r z) = 0 → G x y + G y z + G z x = 0
  equal : ∀ x y, r x = r y → ∀ z, G x z = G y z

def around (e : Fin 5 → ι) (G : ι → ι → ℝ) : ℝ :=
  G (e 0) (e 1) + G (e 1) (e 2) + G (e 2) (e 3) + G (e 3) (e 4) + G (e 4) (e 0)

def value (r : ι → E) (G : ι → ι → ℝ) (a b c : ι) : ℝ :=
  (G b c + G c a + G a b) / det (r a) (r b) (r c)

def balanced (r : ι → E) (g : E) (a : Fin 3 → ι) : Prop := r (a 0) + r (a 1) = r (a 2) + g

def allowed (r : ι → E) (g : E) (G H : ι → ι → ℝ) :=
  ∀ a b c : Fin 3 → ι, balanced r g a → balanced r g b → balanced r g c →
    (∀ i, det (r (a i)) (r (b i)) (r (c i)) ≠ 0) →
    0 ≤ value r G (a 0) (b 0) (c 0) + value r G (a 1) (b 1) (c 1) +
      value r H (a 2) (b 2) (c 2)

/-- For finite labels this is absence of a solution to a finite homogeneous
linear system with one strict inequality. -/
def arrayTest (r : ι → E) (e : Fin 5 → ι) (g : E) :=
  ∀ G H, Arc r G → Arc r H → allowed r g G H → 0 ≤ 2 * around e G + around e H

private def record (P : Set E) (r : ι → E) (f : C(E, ℝ)) (i j : ι) :=
  edgeInt P f (r i) (r j)

private lemma record_arc (hp : IsPentagon P) (r : ι → E) (f : C(E, ℝ)) :
    Arc r (record P r f) := by
  have hF := edgeInt_law hp.1 f
  refine ⟨fun _ _ => hF.1 _ _,?_,?_⟩
  · intro x y z h
    unfold record
    linarith only [hF.flat h]
  · intro x y h z
    unfold record
    rw [h]

private lemma allowed_record (hp : IsPentagon P) (hr : ∀ i, r i ∈ P) {f h : C(E, ℝ)}
    (ht : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x+y=forward P z → 0 ≤ f x + f y + h z) :
    allowed r (centroid P) (record P r f) (record P r h) := by
  intro a b c ha hb hc hd
  have hz (t : Fin 3 → ι) (hh : balanced r (centroid P) t) :
      (r ∘ t) ∈ relation P (forward P) := ⟨fun i => hr _,hh⟩
  have h₀ := test_rows hp ht (hz a ha) (hz b hb) (hz c hc)
  simp only [Function.comp_apply] at h₀
  have h₁ (F : C(E, ℝ)) (i : Fin 3) :
      value r (record P r F) (a i) (b i) (c i) = 2 * tri F (r (a i)) (r (b i)) (r (c i)) :=
    edgeInt_ratio hp F (hr _) (hr _) (hr _) (hd i)
  rw [h₁,h₁,h₁]
  linarith only [h₀]

theorem bound_of_arrays (hp : IsPentagon P) (order : Rim.ordered P p)
    (hr : ∀ i, r i ∈ P) {e : Fin 5 → ι} (he : ∀ j, r (e j) = p j)
    (ht : arrayTest r e (centroid P)) : Bound P (forward P) := by
  intro f h hf
  have hcost := ht _ _ (record_arc hp r f) (record_arc hp r h) (allowed_record hp hr hf)
  have hsum (F : C(E, ℝ)) : around e (record P r F) = 2 * ∫ x in P, F x := by
    simp only [around,record,he]
    exact order.boundary_identity hp F
  rw [hsum,hsum] at hcost
  rw [uniformOn,integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul,
    mul_left_comm (2:ℝ),← mul_add]
  exact mul_nonneg ENNReal.toReal_nonneg (by linarith only [hcost])

end PentMix.Replace
