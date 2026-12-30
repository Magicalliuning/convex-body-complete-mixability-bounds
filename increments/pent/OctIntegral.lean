import OctSpill
import OctClip
import OctAlgebra

/-! Sum the lower bounds on both sides of the central chord. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Eight
open Normalize Slide Chord Pair

variable {P : Set E} {a b : E} {p q L R d s y : ℝ}

/-- Double the lower half of a symmetric band, discarding the other tails. -/
lemma twice {f : ℝ → ℝ} (hi : Integrable f volume) (hn : ∀ t, 0 ≤ f t)
    (hs : ∀ t, f (d-t) = f t) {x : ℝ} (hx : x ≤ d/2) :
    2 * (∫ t in Icc x (d/2), f t) ≤ ∫ t, f t := by
  have ht := reflect_interval f d hx
  simp only [hs,show d-d/2=d/2 by ring] at ht
  rw [two_mul]
  calc
    _ = ∫ t in Icc x (d-x), f t := by
      rw [← join_int hi hx (by linarith : d/2 ≤ d-x),← ht]
    _ ≤ _ := setIntegral_le_integral hi (Filter.Eventually.of_forall hn)

lemma section_integral {f w : ℝ → ℝ} {B : ℝ} (hb : 0 ≤ B) (hd : 0 ≤ d) (hbd : d = 1-B)
    (hi : Integrable f volume) (hw : Integrable w volume)
    (hn : ∀ t, 0 ≤ f t) (hs : ∀ t, f (d-t) = f t)
    (hneg : ∀ y ∈ Icc (-B) (0:ℝ), w y - loss L R d y ≤ f y)
    (hpos : ∀ y ∈ Icc (0:ℝ) (d/2), L+R+(1-(L+R))*y - loss L R d y ≤ f y) :
    2*(∫ t in Icc 0 B, w (-t)) + (1/3-(L+R))*(2*B-1) +
      (1-(L+R))*(1-B)^2/2 + (1+B)*gain L R ≤ ∫ y, f y := by
  have ht := twice hi hn hs (by linarith : -B ≤ d/2)
  have hnegB := neg_nonpos.mpr hb
  have hhalfD : 0 ≤ d/2 := by linarith only [hd]
  rw [← join_int hi hnegB hhalfD] at ht
  have hg : Continuous (loss L R d) := by unfold loss;fun_prop
  have hh : Continuous (fun y => L+R+(1-(L+R))*y) := by fun_prop
  have h₁ : (∫ y in Icc (-B) (0:ℝ), w y - loss L R d y) ≤ ∫ y in Icc (-B) (0:ℝ), f y :=
    setIntegral_mono_on (hw.integrableOn.sub hg.integrableOn_Icc)
      hi.integrableOn measurableSet_Icc hneg
  have h₂ : (∫ y in Icc (0:ℝ) (d/2), L+R+(1-(L+R))*y - loss L R d y) ≤
      ∫ y in Icc (0:ℝ) (d/2), f y :=
    setIntegral_mono_on (hh.integrableOn_Icc.sub hg.integrableOn_Icc)
      hi.integrableOn measurableSet_Icc hpos
  rw [integral_sub hw.integrableOn hg.integrableOn_Icc] at h₁
  rw [integral_sub hh.integrableOn_Icc hg.integrableOn_Icc,affine_int hhalfD] at h₂
  have hr : (∫ t in Icc 0 B, w (-t)) = ∫ t in Icc (-B) (0:ℝ), w t := by
    simpa only [zero_sub,neg_zero] using reflect_interval w 0 hb
  have hp (u v : ℝ) (huv : u ≤ v) :
      (∫ y in Icc u v, loss L R d y) =
      (1/3-gain L R-(1-(L+R))*(d/2))*(v-u)+(1-(L+R))*(v^2-u^2)/2 := by
    rw [show loss L R d = fun y => (1/3-gain L R-(1-(L+R))*(d/2))+(1-(L+R))*y from
      by funext y;unfold loss allowance;ring,affine_int huv]
  rw [hp _ _ hnegB] at h₁
  rw [hp _ _ hhalfD] at h₂
  subst d
  linarith only [h₁,h₂,ht,hr]

namespace Band
variable (h : Band P a b p q L R)
include h

theorem lower_lens (hs : |s-shift L R (height p q)| ≤ allowance L R) :
    3 * volume.real P ≤ 8 * volume.real (lens P (sumPoint P a b s (height p q))) := by
  let B := spanY p q
  let G := mass (back P a b)
  let H := ∫ t in Icc 0 B, back P a b t
  have h₀ : 0 ≤ B := by unfold B;linarith [h.bounds.2.2.1]
  have ht : G-H ≤ 523/1000*large L R + 1/3000 := by
    have e : G = H + ∫ t in Ici B, back P a b t := side_split h.back_int.integrableOn h₀
    have hsp : (∫ t in Ici B, back P a b t) ≤ _ := h.spill
    linarith only [e,hsp]
  have hmin := cost_floor h.bounds.2.1 h.bounds.2.2.1 h.bounds.2.2.2 h.bounds.1
    h.mass_min h.head ht
  have hi := area_by_lines h.toExcluded.independent
    (lens_compact h.hp.1 (sumPoint P a b s (height p q))) (centroid P)
  have hi₁ : Integrable (lengthAt P a b s (height p q)) volume := hi.1
  have hA := section_integral h₀ h.height_bounds.1 rfl hi₁ h.front_int
    (fun _ => measureReal_nonneg) (h.mirror s _) (fun _ he => h.lens_negative hs he) (fun _ he => h.lens_positive hs he)
  have hb : 27/32*mass (back P a b) ≤ factor P a b *
      volume.real (lens P (sumPoint P a b s (height p q))) :=
    hmin.trans (hA.trans_eq hi.2)
  apply le_of_mul_le_mul_left _ h.scale_pos
  linarith only [hb,h.area_bound]

theorem alternative :
    ∃ s, (s=aimL p ∨ s=aimR p) ∧
      3 * volume.real P ≤ 8 * volume.real (lens P (sumPoint P a b s (height p q))) := by
  obtain ⟨s,hs,he⟩ := h.choice
  exact ⟨s,hs,h.lower_lens he⟩

end Band
end PentMix.Table.Eight
