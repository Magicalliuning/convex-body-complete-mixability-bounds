import SkewThreeRim
import SkewThreeWide
import Force

/-! A fixed finite linear test for the outstanding three-copy corner.
The input points are given by the two cut ratios. No search over columns is required. -/
noncomputable section
open Set
namespace PentMix.Table.Param.SkewRimCut
open PentMix PentMix.Table PentMix.Table.Param PentMix.Table.Param.Skew
open PentMix.Table.Param.SkewOut PentMix.Table.Param.SkewThreeRim
open PentMix.Table.Param.SkewThreeWide PentMix.Table.Local Normalize

variable {u v : ℝ}

def site (u v : ℝ) : Fin 12 → E :=
  ![O, B 1, C 1 u, D 1 v, E₀ 1, xy (fx u v) 0, xy 1 (gy u v), xy (fx u v-v) 0,
    xy 0 (1+gy u v-u), xy 0 (level u v), top u v, xy 1 (level u v)]

def col : Fin 5 → Fin 3 → Fin 12 :=
  ![![0,10,11],![1,9,10],![2,5,8],![3,7,6],![4,5,6]]

lemma member (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hout : v*(1+u)<u) (p : Fin 5) : site u v ∘ col p ∈ column u v := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := five_columns hu hv hout
  fin_cases p
  · convert h₀ using 1; ext i; fin_cases i <;> rfl
  · convert h₁ using 1; ext i; fin_cases i <;> rfl
  · convert h₂ using 1; ext i; fin_cases i <;> rfl
  · convert h₃ using 1; ext i; fin_cases i <;> rfl
  · convert h₄ using 1; ext i; fin_cases i <;> rfl

lemma reordered (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hout : v*(1+u)<u) (p : Fin 5) (σ : Equiv.Perm (Fin 3)) :
    (site u v ∘ col p) ∘ σ ∈ column u v := by
  have h := member hu hv hout p
  refine ⟨fun i => h.1 (σ i),?_⟩
  exact (Equiv.sum_comp σ (site u v ∘ col p)).trans h.2

def bill (u v : ℝ) (A : Fin 12 → Fin 12 → ℝ) (i j k : Fin 12) :=
  (A j k + A k i + A i j) / det (site u v i) (site u v j) (site u v k)

structure Cut (u v : ℝ) (A : Fin 12 → Fin 12 → ℝ) : Prop where
  skew : ∀ i j, A i j = -A j i
  root : ∀ i, A 0 i = 0
  bc : A 1 2 = 0
  be : A 1 4 = 0
  boundary : A 2 3 + A 3 4 = -1
  flat : ∀ i j k, det (site u v i) (site u v j) (site u v k) = 0 →
    A i j + A j k + A k i = 0
  rows : ∀ p q r : Fin 5, p ≤ q → q ≤ r → ∀ σ τ : Equiv.Perm (Fin 3),
    (∀ i, det (site u v (col p i)) (site u v (col q (σ i))) (site u v (col r (τ i))) ≠ 0) →
    0 ≤ ∑ i, bill u v A (col p i) (col q (σ i)) (col r (τ i))

lemma pivot_value (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    let g := centroid (Skew.beveled 1 u v)
    det g (pivot g O (B 1) (C 1 u)) (pivot g O (B 1) (E₀ 1)) =
      -(gy u v + (1-u)*fx u v) := by
  have he : centroid (Skew.beveled 1 u v) =
      xy ((1 + fx u v) / 3) ((1 + gy u v) / 3) := by
    ext l
    have h := congrArg (fun p : E => p l) (three_centroid_beveled hu.1 hu.2 hv.1 hv.2)
    rw [← Nat.cast_smul_eq_nsmul ℝ] at h
    fin_cases l <;> simp [xy,PiLp.smul_apply] at h ⊢ <;> linarith
  dsimp only
  rw [he]
  simp only [pivot,det,PiLp.add_apply,PiLp.sub_apply,O,B,C,E₀,x0,x1]
  ring

theorem forced (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (hout : v*(1+u)<u)
    (hf : ¬ Published (Skew.beveled 1 u v) 3) :
    ∃ A, Cut u v A := by
  have hsz := bevel_size hu.1 hu.2 hv.1 hv.2
  have hk := hsz.order.cycle
  have hp := hsz.pent
  have ht := pivot_value hu hv
  have hn : ¬ Mix (Skew.beveled 1 u v) 3 := fun h => hf ((published_iff hp 3).mpr h)
  obtain ⟨G,hg,hi,hvalid,hb⟩ := force_at hp hk hn hk.abc.ne' hk.abe.ne' (by
    rw [ht]
    exact (neg_neg_of_pos (add_pos (gy_bounds hu.1 hu.2 hv.1 hv.2).1
      (mul_pos (sub_pos.mpr hu.2) (fx_bounds hu.1 hu.2 hv.1 hv.2).1))).ne)
  refine ⟨fun i j => G (site u v i) (site u v j),fun _ _ => hg.1 _ _,
    fun i => hi.2.1 (site u v i),hi.2.2.1,hi.2.2.2,?_,?_,?_⟩
  · change G (C 1 u) (D 1 v) + G (D 1 v) (E₀ 1) = -1
    unfold boundary at hb
    linarith only [hb,hi.2.1 (B 1),hi.2.1 (E₀ 1),hi.2.2.1,hg.1 O (E₀ 1)]
  · intro i j k he
    linarith only [hg.flat he]
  · intro p q r _ _ σ τ hd
    exact hvalid _ _ _ (member hu hv hout p) (reordered hu hv hout q σ)
      (reordered hu hv hout r τ) hd

theorem sufficient (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (hout : v*(1+u)<u)
    (hn : ∀ A, ¬ Cut u v A) : Published (Skew.beveled 1 u v) 3 := by
  by_contra hf
  obtain ⟨A,h⟩ := forced hu hv hout hf
  exact hn A h

def CornerWitness (u v : ℝ) : Prop :=
  1/2 < u ∧ u < 1 ∧ 0 < v ∧ v*(1+u) < u ∧
    (∃ A, Cut u v A) ∧ ¬ Published (Skew.beveled 1 u v) 3

/-- A three-copy failure keeps its two cut ratios, up to their exchange. -/
theorem same_cuts (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hf : ¬ Published (Skew.beveled 1 u v) 3) : CornerWitness u v ∨ CornerWitness v u := by
  by_cases h₁ : u ≤ 1/2 ∨ u ≤ v*(1+u)
  · have h₂ : ¬(v ≤ 1/2 ∨ v ≤ u*(1+v)) := fun h => hf (wide_three hu hv h₁ h)
    push Not at h₂
    have hf' : ¬ Published (Skew.beveled 1 v u) 3 := fun h => hf (exchange_n h)
    exact .inr ⟨h₂.1,hv.2,hu.1,h₂.2,forced hv hu h₂.2 hf',hf'⟩
  push Not at h₁
  exact .inl ⟨h₁.1,hu.2,hv.1,h₁.2,forced hu hv h₁.2 hf,hf⟩

def NoCornerCut : Prop :=
  ∀ u v : ℝ, 1/2 < u → u < 1 → 0 < v → v*(1+u) < u → ∀ A, ¬ Cut u v A

theorem of_no_corner_cut (H : NoCornerCut) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) :
    Published (Skew.beveled 1 u v) 3 := by
  by_cases h₁ : u ≤ 1/2 ∨ u ≤ v*(1+u)
  · by_cases h₂ : v ≤ 1/2 ∨ v ≤ u*(1+v)
    · exact wide_three hu hv h₁ h₂
    push Not at h₂
    exact exchange_n (sufficient hv hu h₂.2 (H v u h₂.1 hv.2 hu.1 h₂.2))
  push Not at h₁
  exact sufficient hu hv h₁.2 (H u v h₁.1 hu.2 hv.1 h₁.2)

theorem parallel_three (H : NoCornerCut) {P : Set E} {a b c d e : E}
    (hp : IsPentagon P) (h : Cycle P a b c d e) (hs : Skew.Pairs a b c d e) :
    OMA.S_finance_convex_body_complete_mixability.CompletelyMixable 3
      (OMA.S_finance_convex_body_complete_mixability.uniformOn P) := by
  obtain ⟨p,hp₀,q,hq₀,hc,hd⟩ := Skew.recover h hs
  have hr : det 0 (b-a) (e-a) ≠ 0 := by rw [Slide.chart_det];exact h.abe.ne'
  have he := push (of_no_corner_cut H hp₀ hq₀) hr a
  unfold Skew.beveled O B C D E₀ at he
  rw [frame_hull5] at he
  simp only [frame_xy,zero_smul,one_smul,add_zero] at he
  rw [← hc,← hd,show a+(b-a)=b by abel,show a+(e-a)=e by abel,hull5,← h.vertices,hp.hull] at he
  exact he

end PentMix.Table.Param.SkewRimCut
