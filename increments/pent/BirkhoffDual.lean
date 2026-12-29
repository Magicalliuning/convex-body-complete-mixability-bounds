import SkewOutCore
import Mathlib.Combinatorics.Hall.Finite

/-! General `n`-entry Birkhoff–von Neumann dual allocation lemma for complete
mixability at ANY copy count `n ≥ 1` (generalizing `TwinDual.lean` from `n = 4`
to all `n`, and allowing degenerate triangles via `M i j = 0`, `b i j = 0`).

Given any three columns `X, Y, Z ∈ Dual.slice n P s` and any nonnegative
`n × n` matrix `M` whose row and column sums all equal `t`, if signed
coefficients `b i j` satisfy `det (X i) (Y i) (Z j) * b i j = M i j` for all
`i, j`, then `∑ i, ∑ j, b i j * circulation (edgeInt P f) (X i) (Y i) (Z j) ≥ 0`
for every dual test function `f`. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Birkhoff

/-- A nonnegative `n × n` matrix with constant row and column sum `t`. -/
structure ScaledDS {n : ℕ} (M : Fin n → Fin n → ℝ) (t : ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ M i j
  row_sum : ∀ i, ∑ j, M i j = t
  col_sum : ∀ j, ∑ i, M i j = t

lemma exists_perm_pos {n : ℕ} {M : Fin n → Fin n → ℝ} {t : ℝ}
    (hM : ScaledDS M t) (ht : 0 < t) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, 0 < M i (σ i) := by
  classical
  let nbr : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (fun j => 0 < M i j)
  have hHall : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion nbr).card := by
    intro s
    have hl : (s.card : ℝ) * t = ∑ i ∈ s, ∑ j ∈ s.biUnion nbr, M i j := by
      have h1 : (s.card : ℝ) * t = ∑ i ∈ s, ∑ j, M i j := by
        simp [hM.row_sum]
      rw [h1]
      apply Finset.sum_congr rfl
      intro i hi
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hnp : ¬ 0 < M i j := by
        intro hp
        exact hj (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩)
      exact le_antisymm (le_of_not_gt hnp) (hM.nonneg i j)
    have hr : ∑ i ∈ s, ∑ j ∈ s.biUnion nbr, M i j ≤ ((s.biUnion nbr).card : ℝ) * t := by
      rw [Finset.sum_comm]
      calc ∑ j ∈ s.biUnion nbr, ∑ i ∈ s, M i j
          ≤ ∑ j ∈ s.biUnion nbr, ∑ i : Fin n, M i j :=
            Finset.sum_le_sum fun j _ =>
              Finset.sum_le_univ_sum_of_nonneg fun i => hM.nonneg i j
        _ = ((s.biUnion nbr).card : ℝ) * t := by simp [hM.col_sum]
    have hineq : (s.card : ℝ) * t ≤ ((s.biUnion nbr).card : ℝ) * t := hl.le.trans hr
    have hcard : (s.card : ℝ) ≤ ((s.biUnion nbr).card : ℝ) := le_of_mul_le_mul_right hineq ht
    exact_mod_cast hcard
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hHall
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, fun i => ?_⟩
  exact (Finset.mem_filter.mp (hf_mem i)).2

private def suppCard {n : ℕ} (M : Fin n → Fin n → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Fin n × Fin n => 0 < M p.1 p.2)).card

/-- Dual Birkhoff–von Neumann inequality (proved in 25 lines via Hall's theorem). -/
theorem dual_nonneg {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hc : ∀ σ : Equiv.Perm (Fin n), 0 ≤ ∑ i, c i (σ i))
    {M : Fin n → Fin n → ℝ} {t : ℝ} (hM : ScaledDS M t) :
    0 ≤ ∑ i, ∑ j, M i j * c i j := by
  classical
  cases n with
  | zero => simp
  | succ m =>
    suffices ∀ k : ℕ, ∀ (M : Fin (m + 1) → Fin (m + 1) → ℝ) (t : ℝ),
        suppCard M ≤ k → ScaledDS M t → 0 ≤ ∑ i, ∑ j, M i j * c i j by
      exact this (suppCard M) M t le_rfl hM
    intro k
    induction k with
    | zero =>
      intro M t hk hM
      have hz : ∀ i j, M i j = 0 := by
        intro i j
        by_contra hne
        have hp : 0 < M i j := lt_of_le_of_ne (hM.nonneg i j) (Ne.symm hne)
        have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => 0 < M p.1 p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
        have hpos : 0 < suppCard M := by
          unfold suppCard; exact Finset.card_pos.mpr ⟨(i, j), hmem⟩
        omega
      simp [hz]
    | succ k ih =>
      intro M t hk hM
      have ht_nn : 0 ≤ t := by
        rw [← hM.row_sum 0]
        exact Finset.sum_nonneg fun j _ => hM.nonneg 0 j
      rcases ht_nn.eq_or_lt with rfl | ht_pos
      · have hz : ∀ i j, M i j = 0 := by
          intro i j
          have hs := hM.row_sum i
          have h0 : ∀ j' ∈ Finset.univ, M i j' = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => hM.nonneg i j').mp hs
          exact h0 j (Finset.mem_univ _)
        simp [hz]
      · obtain ⟨σ, hσ⟩ := exists_perm_pos hM ht_pos
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
          (fun i => M i (σ i)) Finset.univ_nonempty
        let ε : ℝ := M i₀ (σ i₀)
        have hε_pos : 0 < ε := hσ i₀
        let M' : Fin (m + 1) → Fin (m + 1) → ℝ :=
          fun i j => M i j - if j = σ i then ε else 0
        have hM' : ScaledDS M' (t - ε) := by
          refine ⟨?_, ?_, ?_⟩
          · intro i j
            dsimp only [M']
            split_ifs with h
            · subst h; exact sub_nonneg.mpr (hi₀ i (Finset.mem_univ _))
            · simpa using hM.nonneg i j
          · intro i
            dsimp only [M']
            rw [Finset.sum_sub_distrib, hM.row_sum i, Finset.sum_ite_eq']
            simp
          · intro j
            dsimp only [M']
            rw [Finset.sum_sub_distrib, hM.col_sum j]
            have hite : (∑ i : Fin (m + 1), if j = σ i then ε else 0) = ε := by
              have heq : ∀ i : Fin (m + 1), (j = σ i) ↔ (i = σ.symm j) := fun i => by
                constructor
                · intro h; apply σ.injective; simpa using h.symm
                · intro h; subst h; simp
              simp_rw [heq]
              rw [Finset.sum_ite_eq']
              simp
            rw [hite]
        have hsupp_lt : suppCard M' < suppCard M := by
          unfold suppCard
          have hsub : Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => 0 < M' p.1 p.2) ⊆
              Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => 0 < M p.1 p.2) := by
            intro p hp
            have hpos := (Finset.mem_filter.mp hp).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only [M'] at hpos
            split_ifs at hpos <;> linarith
          apply Finset.card_lt_card
          refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨(i₀, σ i₀), ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hε_pos⟩
          · intro hp
            have hpos := (Finset.mem_filter.mp hp).2
            simp [M', ε] at hpos
        have hih : 0 ≤ ∑ i, ∑ j, M' i j * c i j := ih M' (t - ε) (by omega) hM'
        have hsplit : ∑ i, ∑ j, M i j * c i j =
            (∑ i, ∑ j, M' i j * c i j) + ε * ∑ i, c i (σ i) := by
          have hrow : ∀ i : Fin (m + 1),
              ∑ j, M i j * c i j = (∑ j, M' i j * c i j) + ε * c i (σ i) := by
            intro i
            have : ∀ j : Fin (m + 1),
                M i j * c i j = M' i j * c i j + (if j = σ i then ε * c i j else 0) := by
              intro j
              dsimp only [M']
              split_ifs <;> ring
            simp_rw [this]
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp
          simp_rw [hrow]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hsplit]
        exact add_nonneg hih (mul_nonneg hε_pos.le (hc σ))

/-- A single doubly-stochastic triple-column block `(X, Y, Z, M, b)` automatically
satisfies the dual inequality for every pentagon `P` and every `n ≥ 1`.
Degenerate entries (`det = 0`) are permitted whenever `M i j = 0` and `b i j = 0`. -/
structure Block (P : Set E) (s : E) (n : ℕ)
    (X Y Z : Fin n → E) (b M : Fin n → Fin n → ℝ) : Prop where
  memX : X ∈ Dual.slice n P s
  memY : Y ∈ Dual.slice n P s
  memZ : Z ∈ Dual.slice n P s
  area : ∀ i j, det (X i) (Y i) (Z j) * b i j = M i j
  ds : ∃ t, ScaledDS M t

def blockSum {n : ℕ} (X Y Z : Fin n → E) (b : Fin n → Fin n → ℝ) (F : E → E → ℝ) : ℝ :=
  ∑ i, ∑ j, b i j * circulation F (X i) (Y i) (Z j)

theorem Block.nonneg {P : Set E} {s : E} {n : ℕ} {X Y Z : Fin n → E}
    {b M : Fin n → Fin n → ℝ} (h : Block P s n X Y Z b M)
    (hp : IsPentagon P) {f : C(E, ℝ)}
    (hf : ∀ x ∈ Dual.slice n P s, 0 ≤ ∑ i, f (x i)) :
    0 ≤ blockSum X Y Z b (edgeInt P f) := by
  obtain ⟨t, ht⟩ := h.ds
  have hc : ∀ σ : Equiv.Perm (Fin n), 0 ≤ ∑ i, 2 * tri f (X i) (Y i) (Z (σ i)) := by
    intro σ
    rw [← Finset.mul_sum]
    have hZσ : (fun i => Z (σ i)) ∈ Dual.slice n P s :=
      ⟨fun i => h.memZ.1 (σ i), (Equiv.sum_comp σ Z).trans h.memZ.2⟩
    exact mul_nonneg (by norm_num) (tri_nonneg hp.2.1 hf h.memX h.memY hZσ)
  have hd := dual_nonneg (c := fun i j => 2 * tri f (X i) (Y i) (Z j)) hc ht
  refine hd.trans_eq ?_
  unfold blockSum
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have ha := row_area hp f (h.memX.1 i) (h.memY.1 i) (h.memZ.1 j)
  rw [← h.area i j]
  calc det (X i) (Y i) (Z j) * b i j * (2 * tri f (X i) (Y i) (Z j))
      = b i j * (det (X i) (Y i) (Z j) * (2 * tri f (X i) (Y i) (Z j))) := by ring
    _ = b i j * circulation (edgeInt P f) (X i) (Y i) (Z j) := by rw [ha]

/-- Helper: permute any slice by `σ : Equiv.Perm (Fin n)`. -/
lemma perm_slice {P : Set E} {s : E} {n : ℕ} {X : Fin n → E}
    (hX : X ∈ Dual.slice n P s) (σ : Equiv.Perm (Fin n)) :
    (fun i => X (σ i)) ∈ Dual.slice n P s := by
  refine ⟨fun i => hX.1 (σ i), ?_⟩
  exact (Equiv.sum_comp σ X).trans hX.2

/-- Soundness for any finite sum of Birkhoff blocks whose weighted circulation equals
`W * boundary F a b c d e` with `W > 0`. -/
theorem published_of_blocks {P : Set E} {a b c d e s : E} {n : ℕ} [NeZero n]
    (hp : IsPentagon P) (hk : Cycle P a b c d e) {W : ℝ} (hW : 0 < W)
    {m : ℕ}
    (X Y Z : Fin m → Fin n → E)
    (coef M : Fin m → Fin n → Fin n → ℝ)
    (hB : ∀ r, Block P s n (X r) (Y r) (Z r) (coef r) (M r))
    (hid : ∀ F : E → E → ℝ, PathLaw F →
      ∑ r, blockSum (X r) (Y r) (Z r) (coef r) F = W * boundary F a b c d e) :
    Published P n := by
  have hj : Joint P n s := by
    apply Dual.joint_of_test hp
    intro f hf
    have hsum : 0 ≤ ∑ r, blockSum (X r) (Y r) (Z r) (coef r) (edgeInt P f) :=
      Finset.sum_nonneg fun r _ => (hB r).nonneg hp hf
    rw [hid _ (edgeInt_law hp.1 f), hk.boundary_identity hp] at hsum
    rw [uniformOn, integral_smul_measure, smul_eq_mul]
    exact mul_nonneg ENNReal.toReal_nonneg
      (nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hsum hW) (by norm_num))
  apply (published_iff hp _).mpr
  rw [Mix, ← hj.sum_eq_centroid hp]
  exact hj

end PentMix.Table.Param.Birkhoff
