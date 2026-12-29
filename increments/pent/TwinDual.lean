import FourBasics

/-! Opposite-edge allocations on four nodes. A row may be paired with
any different row. This criterion is independent of the geometry. -/
noncomputable section
namespace PentMix.Table.Twin

abbrev Q := Fin 4 → ℝ
abbrev Costs := Fin 4 → Fin 3 → ℝ

def Good (b s : Q) := (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ s i) ∧
  (∑ i, b i) = ∑ i, s i ∧ (∀ i, b i + s i ≤ ∑ j, b j)

lemma paired_nonneg {b s x y : Q} (h : Good b s)
    (hp : ∀ i j, i ≠ j → 0 ≤ x i + y j) :
    0 ≤ ∑ i, (b i*x i+s i*y i) := by
  obtain ⟨hb,hs,he,hh⟩ := h
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
  by_cases hv : 0 ≤ x i+y j
  · have hl := Finset.sum_le_sum (s := Finset.univ) (fun k hk =>
      add_le_add (mul_le_mul_of_nonneg_left (hi k hk) (hb k))
        (mul_le_mul_of_nonneg_left (hj k hk) (hs k)))
    apply le_trans _ hl
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,he,← mul_add]
    exact mul_nonneg (Finset.sum_nonneg fun k _ => hs k) hv
  have hij : i=j := by_contra fun hn => hv (hp i j hn)
  subst j
  have step (k : Fin 4) :
      b k*(-y i)+s k*(-x i)+(if i=k then (b i+s i)*(x i+y i) else 0) ≤
      b k*x k+s k*y k := by
    split
    · subst k
      exact le_of_eq (by ring)
    · rename_i hn
      linarith only [mul_nonneg (hb k) (hp _ _ (Ne.symm hn)),mul_nonneg (hs k) (hp _ _ hn)]
  apply le_trans _ (Finset.sum_le_sum fun k _ => step k)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,
    ← he,Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]
  linarith only [mul_le_mul_of_nonpos_right (hh i) (le_of_not_ge hv)]

def pairCost (f g : Costs) (i j : Fin 4) (z : Fin 3 × Bool) :=
  if z.2 then f i z.1 + g j z.1 else f j z.1 + g i z.1

def Compatible (f g : Costs) : Prop :=
  ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ∀ a b, 0 ≤ pairCost f g i j a + pairCost f g k l b

lemma min_pair (f g : Costs) (i j : Fin 4) :
    ∃ c : ℝ, (∀ k, c ≤ f i k + g j k ∧ c ≤ f j k + g i k) ∧
      ∃ z, c = pairCost f g i j z := by
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image Finset.univ (pairCost f g i j) Finset.univ_nonempty
  refine ⟨_,fun k => ?_,z,rfl⟩
  exact ⟨hz (k,true) (Finset.mem_univ _),hz (k,false) (Finset.mem_univ _)⟩

lemma Compatible.potentials {f g : Costs} (h : Compatible f g) :
    ∃ u : Q, ∑ i, u i = 0 ∧ ∀ i j, i ≠ j → ∀ k, u i + u j ≤ f i k+g j k := by
  obtain ⟨r,hr,z,hz⟩ := min_pair f g 0 1
  obtain ⟨s,hs,w,hw⟩ := min_pair f g 0 2
  obtain ⟨t,ht,v,hv⟩ := min_pair f g 0 3
  have h1 (k : Fin 3) : -r ≤ f 2 k+g 3 k ∧ -r ≤ f 3 k+g 2 k := by
    have hh := h 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) z
    rw [hz]
    exact ⟨neg_le_iff_add_nonneg'.mpr (hh (k,true)),neg_le_iff_add_nonneg'.mpr (hh (k,false))⟩
  have h2 (k : Fin 3) : -s ≤ f 1 k+g 3 k ∧ -s ≤ f 3 k+g 1 k := by
    have hh := h 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) w
    rw [hw]
    exact ⟨neg_le_iff_add_nonneg'.mpr (hh (k,true)),neg_le_iff_add_nonneg'.mpr (hh (k,false))⟩
  have h3 (k : Fin 3) : -t ≤ f 1 k+g 2 k ∧ -t ≤ f 2 k+g 1 k := by
    have hh := h 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) v
    rw [hv]
    exact ⟨neg_le_iff_add_nonneg'.mpr (hh (k,true)),neg_le_iff_add_nonneg'.mpr (hh (k,false))⟩
  let a := (r+s+t)/2
  refine ⟨![a,r-a,s-a,t-a],?_,?_⟩
  · rw [Fin.sum_univ_four]
    simp [a]
    ring
  intro i j hne k
  fin_cases i <;> fin_cases j <;> try exact (hne rfl).elim
  all_goals simp [a]
  all_goals linarith only [(hr k).1,(hr k).2,(hs k).1,(hs k).2,(ht k).1,(ht k).2,
    (h1 k).1,(h1 k).2,(h2 k).1,(h2 k).2,(h3 k).1,(h3 k).2]

def WeightOK (b s : Costs) (t : ℝ) : Prop :=
  (∀ i, (∑ k, (b i k + s i k)) = t) ∧ ∀ k, Good (fun i => b i k) (fun i => s i k)

def payoff (b s f g : Costs) := ∑ i, ∑ k, (b i k*f i k+s i k*g i k)

theorem allocate {b s f g : Costs} {t : ℝ} (h : Compatible f g) (hw : WeightOK b s t) :
    0 ≤ payoff b s f g := by
  obtain ⟨u,hu,hl⟩ := h.potentials
  have hk (k : Fin 3) := paired_nonneg (hw.2 k) (x:=fun i => f i k-u i)
    (y:=fun i => g i k-u i) (fun i j hij => by linarith only [hl i j hij k])
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun k _ => hk k)
  rw [Finset.sum_comm] at hs
  have hr (i : Fin 4) : ∑ k, (b i k*(f i k-u i)+s i k*(g i k-u i)) =
      (∑ k, (b i k*f i k+s i k*g i k)) - t*u i := by
    rw [← hw.1 i,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [hr] at hs
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hu,mul_zero,sub_zero] at hs
  exact hs

end PentMix.Table.Twin
