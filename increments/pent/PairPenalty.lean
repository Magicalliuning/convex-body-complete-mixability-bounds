import PairedTriple

/-! A continuous lower envelope on the common coordinate, used to glue
two dual inequalities. No regularity of a conditional law is needed. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Replace

variable {P : Set E} {n : ℕ}

/-- On a compact domain a strictly positive test on the zero set admits a
nonnegative extension by a finite multiple of a nonnegative residual. -/
lemma penalty {X : Type} [TopologicalSpace X] {S : Set X} (hk : IsCompact S)
    {F r : X → ℝ} (hf : Continuous F) (hr : Continuous r)
    (hn : ∀ x ∈ S, 0 ≤ r x) (h : ∀ x ∈ S, r x = 0 → 0 < F x) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ S, 0 ≤ F x + L * r x := by
  let T := S ∩ {x | F x ≤ 0}
  have ht : IsCompact T := hk.inter_right (isClosed_le hf continuous_const)
  have hpos : ∀ x ∈ T, 0 < r x := by
    intro x hx
    exact (hn x hx.1).lt_of_ne fun he => (h x hx.1 he.symm).not_ge hx.2
  by_cases he : T.Nonempty
  · have hc : ContinuousOn (fun x => -F x / r x) T :=
      hf.neg.continuousOn.div hr.continuousOn (fun x hx => (hpos x hx).ne')
    obtain ⟨z,_,hz⟩ := ht.exists_isMaxOn he hc
    let L := max 0 (-F z / r z)
    have hL : 0 ≤ L := le_max_left _ _
    refine ⟨L,hL,fun x hx => ?_⟩
    rcases le_total (F x) 0 with hh|hh
    · have hx' : x ∈ T := ⟨hx,hh⟩
      have h₀ : -F x / r x ≤ L := (hz hx').trans (le_max_right _ _)
      linarith only [(div_le_iff₀ (hpos x hx')).mp h₀]
    exact add_nonneg hh (mul_nonneg hL (hn x hx))
  refine ⟨0,le_rfl,fun x hx => ?_⟩
  have h₀ : 0 < F x := lt_of_not_ge fun e => he ⟨x,hx,e⟩
  simpa using h₀.le

lemma penalize (hp : IsPentagon P) (f : C(E, ℝ))
    (ht : ∀ x ∈ Dual.slice n P (n • centroid P), 0 < ∑ i, f (x i)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : Fin n → E, (∀ i, x i ∈ P) →
      0 ≤ (∑ i, f (x i)) + L * ‖(∑ i, x i) - n • centroid P‖ := by
  have hf : Continuous (fun x : Fin n → E => ∑ i, f (x i)) :=
    continuous_finsetSum _ fun i _ => (map_continuous f).comp (continuous_apply i)
  have hs : Continuous (fun x : Fin n → E => ∑ i, x i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  exact penalty (isCompact_pi_infinite fun _ : Fin n => hp.1) hf
    ((hs.sub (continuous_const (y:=n • centroid P))).norm) (fun _ _ => norm_nonneg _)
    (fun x hx hz => ht x ⟨hx,sub_eq_zero.mp (norm_eq_zero.mp hz)⟩)

def cost (f : C(E, ℝ)) (g : E) (L : ℝ) (a : E × E) (z : E) :=
  f a.1 + f a.2 + L * dist (a.1 + a.2 - g) z

lemma envelope (hp : IsPentagon P) (f : C(E, ℝ)) {L : ℝ} (hL : 0 ≤ L) :
    ∃ H : C(E, ℝ), (∀ z, ∀ a ∈ P, ∀ b ∈ P, H z ≤ cost f (centroid P) L (a,b) z) ∧
      ∀ z, ∃ a ∈ P, ∃ b ∈ P, H z = cost f (centroid P) L (a,b) z := by
  let c := cost f (centroid P) L
  have hn : (P ×ˢ P).Nonempty := by
    have hg := Pair.centroid_mem hp
    exact ⟨(centroid P,centroid P),hg,hg⟩
  have hc (z : E) : Continuous (fun a => c a z) :=
    ((f.continuous.comp continuous_fst).add (f.continuous.comp continuous_snd)).add
      (continuous_const.mul (((continuous_fst.add continuous_snd).sub continuous_const).dist
        continuous_const))
  choose w hw hmin using fun z => (hp.1.prod hp.1).exists_isMinOn hn (hc z).continuousOn
  let H := fun z => c (w z) z
  have hle (x y : E) : H x - H y ≤ L * dist x y := by
    have h₁ : H x ≤ c (w y) x := hmin x (hw y)
    have h₂ := mul_le_mul_of_nonneg_left
      (dist_triangle ((w y).1 + (w y).2 - centroid P) y x) hL
    rw [dist_comm y x] at h₂
    change c (w x) x ≤ _ at h₁
    simp only [H,c,cost] at h₁ ⊢
    linarith only [h₁,h₂]
  have hcont : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro x
    refine Metric.continuousAt_iff.mpr (fun ε hε => ⟨ε/(L+1),by positivity,?_⟩)
    intro y hy
    have h₁ : L * dist y x < ε := by
      have ht := (lt_div_iff₀ (by positivity : 0 < L + 1)).mp hy
      linarith only [ht,show 0 ≤ dist y x from dist_nonneg]
    rw [Real.dist_eq,abs_lt]
    have h₂ := hle x y
    rw [dist_comm x y] at h₂
    exact ⟨by linarith only [h₂,h₁],(hle y x).trans_lt h₁⟩
  refine ⟨⟨H,hcont⟩,fun z a ha b hb => hmin z (show (a,b) ∈ P ×ˢ P from ⟨ha,hb⟩),?_⟩
  exact fun z => ⟨(w z).1,(hw z).1,(w z).2,(hw z).2,rfl⟩

end PentMix.Replace
