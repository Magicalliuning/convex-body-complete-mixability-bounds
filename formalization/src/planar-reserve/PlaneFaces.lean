import GaugePlane

/- A finite set of supporting forms. Repeated copies of a form are removed
   by using a finset, so ties are contained in finitely many proper lines. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace GaugePlane

structure Polygon (p : V → ℝ) where
  geom : Shape p
  faces : Finset Form
  minor : ∀ a ∈ faces, ∀ x, a x ≤ p x
  attain : ∀ x, ∃ a ∈ faces, a x = p x

variable {p : V → ℝ}

namespace Polygon

abbrev Face (P : Polygon p) := ↥P.faces

variable (P : Polygon p)

theorem hit (x : V) : ∃ a : P.Face, a.val x = p x := by
  obtain ⟨a,ha,h⟩ := P.attain x
  exact ⟨⟨a,ha⟩,h⟩

theorem below (a : P.Face) (x : V) : a.val x ≤ p x := P.minor _ a.property x

def Peak (a : P.Face) (x : V) : Prop :=
  a.val x = p x ∧ ∀ b : P.Face, b ≠ a → b.val x < p x

theorem peak_unique {a b : P.Face} {x : V} (ha : P.Peak a x) (hb : b.val x = p x) :
    b = a := by
  by_contra h
  exact (ha.2 b h).ne hb

theorem peak_meas (a : P.Face) : MeasurableSet {x | P.Peak a x} := by
  have he : {x | P.Peak a x} = {x | a.val x = p x} ∩
      ⋂ b : P.Face, ⋂ (_ : b ≠ a), {x | b.val x < p x} := by
    ext x
    simp [Peak]
  rw [he]
  exact (measurableSet_eq_fun a.val.continuous_of_finiteDimensional.measurable
    P.geom.cont.measurable).inter (MeasurableSet.iInter fun b =>
    MeasurableSet.iInter fun _ => measurableSet_lt b.val.continuous_of_finiteDimensional.measurable
      P.geom.cont.measurable)

theorem peak_ae : ∀ᵐ x ∂(volume : Measure V), ∃ a, P.Peak a x := by
  have := area_haar
  have h : ∀ᵐ x ∂(volume : Measure V), ∀ a b : P.Face, a ≠ b → a.val x ≠ b.val x := by
    apply ae_all_iff.mpr
    intro a
    apply ae_all_iff.mpr
    intro b
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ hne => False.elim (hne hab)
    have hn : LinearMap.ker (a.val - b.val) ≠ ⊤ := by
      rw [Ne, LinearMap.ker_eq_top, sub_eq_zero]
      exact fun h => hab (Subtype.ext h)
    have hk := Measure.addHaar_submodule volume _ hn
    have hn' : ∀ᵐ x ∂(volume : Measure V), x ∉ LinearMap.ker (a.val - b.val) := by
      rw [ae_iff]
      simp only [not_not]
      exact hk
    filter_upwards [hn'] with x hx _ he
    exact hx (LinearMap.mem_ker.mpr (by simp [he]))
  filter_upwards [h] with x hx
  obtain ⟨a,ha⟩ := P.hit x
  refine ⟨a,ha,fun b hb => (P.below b x).lt_of_ne ?_⟩
  rw [← ha]
  exact hx b a hb

end Polygon

def gap (p : V → ℝ) (a : Form) (y : V) := p y - a y

theorem gap_cont (hp : Shape p) (a : Form) : Continuous (gap p a) :=
  hp.cont.sub a.continuous_of_finiteDimensional

theorem Polygon.gap_strict (P : Polygon p) {x : V} {a : P.Face} (ha : P.Peak a x)
    {y : V} {u r : ℝ} (hu : 0 < u) (hy : gap p a.val y ≤ u) (hr : 0 < r) :
    gap p a.val (y + r • x) < u := by
  obtain ⟨b,hb⟩ := P.hit (y + r • x)
  rw [gap, ← hb]
  by_cases h : b = a
  · simpa [h] using hu
  rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have he := ha.2 b h
  rw [← ha.1] at he
  unfold gap at hy
  linarith only [P.below b y,hy,mul_lt_mul_of_pos_left he hr]

end GaugePlane
