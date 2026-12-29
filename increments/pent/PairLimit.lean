import StripCap
import ThreeExample

/- On the earlier exact all-count example the common sufficient
criterion fails already for three copies. This is a limitation of
the two-free-point argument. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Five.Sample.PairLimit
open LocalAreas Pair Normalize

lemma valid : IsPentagon K := ordered.isPentagon

open Classical in
def sites : Finset E := {a,b,d}

lemma indep : AffineIndependent ℝ ![a,b,d] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hs he i
  rw [Finset.weightedVSub_eq_linear_combination _ hs,Fin.sum_univ_three] at he
  rw [Fin.sum_univ_three] at hs
  change w 0 • a + w 1 • b + w 2 • d = 0 at he
  have hx := congrArg (fun p : E => p 0) he
  have hy := congrArg (fun p : E => p 1) he
  norm_num [a,b,d,PiLp.smul_apply,PiLp.add_apply] at hx hy
  fin_cases i <;> dsimp <;> linarith only [hx,hy,hs]

lemma legitimate : Contacts K sites := by
  classical
  have ha : a ∈ sites := by simp [sites]
  have hb : b ∈ sites := by simp [sites]
  have hd : d ∈ sites := by simp [sites]
  constructor
  · intro x hx
    change x ∈ sites at hx
    simp only [sites,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with h|h|h <;> subst x
    · exact ordered.cycle.mem
    · exact ordered.cycle.next.mem
    exact ordered.cycle.next.next.next.mem
  · have ht : V (19/55) (13/33) ∈ S := by norm_num [S]
    have hv := pt_mem (convex_convexHull ℝ (sites:Set E))
      (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb) (subset_convexHull ℝ _ hd) ht
    rw [mean]
    convert hv using 1
    ext i
    fin_cases i <;> norm_num [pt,a,b,d,PiLp.smul_apply,PiLp.add_apply]
  · have he : range ![a,b,d] = (sites:Set E) := by
      ext x
      simp [sites,Matrix.range_cons,Matrix.range_empty]
      tauto
    have hi := indep.range
    rw [he] at hi
    exact hi
  unfold sites
  exact (Finset.card_insert_le _ _).trans (by
    have h := Finset.card_insert_le b ({d} : Finset E)
    rw [Finset.card_singleton] at h
    omega)

def s₁ := (3:ℕ) • centroid K - a
def s₂ := (3:ℕ) • centroid K - b
def s₃ := (3:ℕ) • centroid K - d

lemma sums : s₁ = V (-3/5) (3/5) ∧ s₂ = V (17/5) (8/5) ∧ s₃ = V (-18/5) (13/5) := by
  refine ⟨?_,?_,?_⟩
  all_goals
    simp only [s₁,s₂,s₃,mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext j
    fin_cases j <;> norm_num [a,b,d,PiLp.smul_apply,PiLp.sub_apply]

lemma edges {p : E} (h : p ∈ K) :
    0 ≤ p 0 - 4*p 1 + 8 ∧ 0 ≤ p 0 + 4*p 1 ∧ 0 ≤ p 1 ∧
    0 ≤ 3 - p 0 - p 1 ∧ 0 ≤ 4 - p 0 - 2*p 1 := by
  have e := ordered.cycle
  have h₀ := e.left valid h
  have h₁ := e.next.left valid h
  have h₂ := e.next.next.left valid h
  have h₃ := e.next.next.next.left valid h
  have h₄ := e.next.next.next.next.left valid h
  norm_num [det,a,b,c,d,x] at h₀ h₁ h₂ h₃ h₄
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

lemma three_caps :
    volume.real (lens K s₁) ≤ 27/25 ∧ volume.real (lens K s₂) ≤ 7/5 ∧
    volume.real (lens K s₃) ≤ 17/10 := by
  have h₁ := strip_cap valid (V 0 0) (V 1 0) (V 4 1) s₁
    (by
      intro p hp
      have h := edges hp
      norm_num [frame,PiLp.add_apply,PiLp.smul_apply]
      constructor <;> linarith)
    (by norm_num [sums.1,frame,PiLp.add_apply,PiLp.smul_apply])
    (by norm_num [sums.1,frame,PiLp.add_apply,PiLp.smul_apply])
  have h₂ := strip_cap valid (V 3 4) (V (-1) (-1)) (V (-1) (-2)) s₂
    (by
      intro p hp
      have h := edges hp
      norm_num [frame,PiLp.add_apply,PiLp.smul_apply]
      constructor <;> linarith)
    (by norm_num [sums.2.1,frame,PiLp.add_apply,PiLp.smul_apply])
    (by norm_num [sums.2.1,frame,PiLp.add_apply,PiLp.smul_apply])
  have h₃ := strip_cap valid (V 8 0) (V 1 1) (V (-4) 4) s₃
    (by
      intro p hp
      have h := edges hp
      norm_num [frame,PiLp.add_apply,PiLp.smul_apply]
      constructor <;> linarith)
    (by norm_num [sums.2.2,frame,PiLp.add_apply,PiLp.smul_apply])
    (by norm_num [sums.2.2,frame,PiLp.add_apply,PiLp.smul_apply])
  norm_num [sums.1,sums.2.1,sums.2.2,det,frame,PiLp.add_apply,PiLp.smul_apply] at h₁ h₂ h₃ ⊢
  refine ⟨?_,?_,?_⟩ <;> linarith

def unionD := lens K s₁ ∪ lens K s₂ ∪ lens K s₃

lemma contains : Contains K 1 sites unionD := by
  intro p hp
  have hk := hp 0
  simp only [sites,Finset.mem_insert,Finset.mem_singleton] at hk
  rw [sumFor,Fin.sum_univ_one]
  rcases hk with h|h|h <;> rw [h]
  · exact subset_union_left.trans subset_union_left
  · exact subset_union_right.trans subset_union_left
  exact subset_union_right

lemma sub : unionD ⊆ K :=
  union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left

lemma meas : MeasurableSet unionD := by
  have hm := valid.1.measurableSet
  exact ((Pair.measurable hm s₁).union (Pair.measurable hm s₂)).union (Pair.measurable hm s₃)

lemma small : volume.real unionD ≤ 209/50 := by
  apply le_trans (cap_union valid s₁ s₂ s₃)
  linarith only [three_caps.1,three_caps.2.1,three_caps.2.2]

lemma area : volume.real K = 15/2 := by
  rw [K,ordered.cycle.area valid,S_area]
  norm_num [twice,det,a,b,c,d,x]

theorem bound (l : ℕ) (p : Fin l → Fin 1 → E) (w : Fin l → E → ℝ)
    (h : Routing K sites p w) : LocalAreas.weight K w ≤ 209/50 :=
  (universal_cap valid h meas sub contains).trans small

theorem obstruction : ¬ Good K 1 := by
  apply not_good valid legitimate meas sub contains
  rw [area]
  norm_num
  linarith only [small]

theorem strict_limit :
    IsPentagon K ∧ (∀ n : ℕ, 3 ≤ n → Published K n) ∧ ¬ Good K 1 ∧ ¬ Two K 1 :=
  ⟨valid,every,obstruction,fun h => obstruction (from_two valid h)⟩

end PentMix.Table.Five.Sample.PairLimit
