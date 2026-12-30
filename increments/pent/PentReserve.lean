import PRound
import OffsetLens
import CentroidChord

/-! Integral cost of repeating a reflected pair in a constant-sum tuple. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Reserve
open Pair Slide

variable {P : Set E} {f : E → ℝ} {A : Finset E} {M : ℝ} {n i j k r : ℕ}
  {a b c s : E}

def Packet (P : Set E) (f : E → ℝ) (n : ℕ) (s : E) (d : ℝ) : Prop :=
  ∃ p : Fin n → E, (∀ l, p l ∈ P) ∧ ∑ l, p l = s ∧ ∑ l, f (p l) = d

lemma copies (f : E → ℝ) (ha : a ∈ P) (i : ℕ) :
    Packet P f i (i • a) (i * f a) := by
  refine ⟨fun _ => a, fun _ => ha, ?_, ?_⟩
  · simp
  · simp [nsmul_eq_mul]

lemma append_packet {x y : E} {p q : ℝ} (h : Packet P f i x p) (g : Packet P f j y q) :
    Packet P f (i+j) (x+y) (p+q) := by
  obtain ⟨u,hu,hu₁,hu₂⟩ := h
  obtain ⟨v,hv,hv₁,hv₂⟩ := g
  refine ⟨Fin.append u v, ?_, ?_, ?_⟩
  · intro l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · rw [Fin.append_left]
      exact hu l
    · rw [Fin.append_right]
      exact hv l
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,hu₁,hv₁]
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,hu₂,hv₂]

lemma pair_cost (h : Gap P n A f M) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hn : i+j+k+r+r=n)
    (he : i • a + j • b + k • c + r • s = n • centroid P)
    (x : E) (hx : x ∈ lens P s) : M ≤ (r:ℝ) * (f x + f (s-x)) := by
  have p := append_packet (append_packet (append_packet (append_packet (copies f (h.pts.inside ha) i)
    (copies f (h.pts.inside hb) j)) (copies f (h.pts.inside hc) k))
    (copies f hx.1 r)) (copies f (show s-x ∈ P from hx.2) r)
  have e : i • a + j • b + k • c + r • x + r • (s-x) = n • centroid P := by
    rw [add_assoc, ← smul_add, show x + (s-x) = s by abel, he]
  rw [hn,e] at p
  obtain ⟨u,hu,hs,hcost⟩ := p
  have H := h.test u ⟨hu,hs⟩
  rw [hcost,(h.vanish _ ha).self_of_nhds,(h.vanish _ hb).self_of_nhds,
    (h.vanish _ hc).self_of_nhds] at H
  simpa only [mul_zero,zero_add,mul_add] using H

theorem repeat_bound (h : Gap P n A f M) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hr : 0 < r) (hn : i+j+k+r+r=n)
    (he : i • a + j • b + k • c + r • s = n • centroid P) :
    (n:ℝ) * volume.real (lens P s) < 2 * (r:ℝ) * volume.real P := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have sub : lens P s ⊆ P := inter_subset_left
  have hi : IntegrableOn f P volume := h.cont.continuousOn.integrableOn_compact h.hp.1
  have hf : IntegrableOn f (lens P s) volume := hi.mono_set sub
  have hj : IntegrableOn (fun x => f (s-x)) (lens P s) volume :=
    ((h.cont.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      h.hp.1).mono_set sub
  have ht : IntegrableOn (fun _ => M / r) (lens P s) volume :=
    integrableOn_const (finite_part h.hp sub)
  have hbnd := setIntegral_mono_on ht (hf.add hj) (Pair.measurable h.hp.1.measurableSet s)
    (fun x hx => (div_le_iff₀' hr').mpr (pair_cost h ha hb hc hn he x hx))
  change (∫ _ in lens P s, M / r) ≤ ∫ x in lens P s, f x + f (s-x) at hbnd
  rw [setIntegral_const,smul_eq_mul,integral_add hf hj,refl_int,← two_mul,
    ← mul_div_assoc,div_le_iff₀ hr'] at hbnd
  have hu : (∫ x in lens P s, f x) ≤ ∫ x in P, f x :=
    setIntegral_mono_set hi (Filter.Eventually.of_forall h.nn)
      (Filter.Eventually.of_forall (fun _ hx => hx.1))
  apply lt_of_mul_lt_mul_left _ h.pos.le
  linarith only [mul_le_mul_of_nonneg_left hbnd (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ (n:ℝ) * r by positivity),
    mul_lt_mul_of_pos_left h.small hr']

lemma combo (hp : Convex ℝ P) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u+v+w=1) :
    u • a + v • b + w • c ∈ P := by
  have H : (∑ l : Fin 3, (![u,v,w] l : ℝ) • (![a,b,c] l : E)) ∈ P := by
    apply hp.sum_mem
    · intro l _
      fin_cases l <;> assumption
    · simpa [Fin.sum_univ_three] using hs
    · intro l _
      fin_cases l <;> assumption
  simpa [Fin.sum_univ_three] using H

end PentMix.Table.Reserve
