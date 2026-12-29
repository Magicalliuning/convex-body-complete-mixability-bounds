import StrictShapes

/- An open set in the normalized parameter chart contains blocks of
integer grid points at all sufficiently fine resolutions. -/
noncomputable section
open Set
namespace PentMix.Table.Skip

abbrev Grid (N : ℕ) := Fin N × Fin N × Fin N × Fin N

def site {N : ℕ} (j : Grid N) : Par :=
  ((j.1.val:ℝ)/N,(j.2.1.val:ℝ)/N,(j.2.2.1.val:ℝ)/N,(j.2.2.2.val:ℝ)/N)

def count (N : ℕ) (U : Set Par) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j : Grid N => site j ∈ U)).card

lemma count_mono {U V : Set Par} (h : U ⊆ V) (N : ℕ) : count N U ≤ count N V := by
  classical
  apply Finset.card_le_card
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h (Finset.mem_filter.mp hj).2⟩

lemma count_zero {U : Set Par} {N : ℕ} (h : 0 < count N U) : U.Nonempty := by
  classical
  obtain ⟨j,hj⟩ := Finset.card_pos.mp h
  exact ⟨_,(Finset.mem_filter.mp hj).2⟩

lemma block {x δ : ℝ} {N K : ℕ} (hx : 0 ≤ x) (ht : δ ≤ 1-x)
    (hd : 1/(K:ℝ) < δ) (hk : 0 < K) (hn : K ≤ N) :
    ∃ f : Fin (N/K) → Fin N, Function.Injective f ∧
      ∀ i, dist ((f i).val/(N:ℝ)) x < δ := by
  let b := ⌊(N:ℝ)*x⌋₊
  have hN : 0 < (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le hk hn)
  have hK : 0 < (K:ℝ) := by exact_mod_cast hk
  have h₁ : (b:ℝ) ≤ N*x := Nat.floor_le (mul_nonneg hN.le hx)
  have h₂ : (N:ℝ)*x < b+1 := Nat.lt_floor_add_one _
  have h₃ : ((N/K:ℕ):ℝ) ≤ N * (1/(K:ℝ)) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hK]
    exact_mod_cast Nat.div_mul_le_self N K
  have h₄ : ((N/K:ℕ):ℝ) < N*δ :=
    h₃.trans_lt (mul_lt_mul_of_pos_left hd hN)
  have h₅ : 1 ≤ ((N/K:ℕ):ℝ) := by exact_mod_cast Nat.div_pos hn hk
  have h₆ : ∀ i : Fin (N/K), b+i.val < N := by
    intro i
    have hi : (i.val:ℝ) < ((N/K:ℕ):ℝ) := by exact_mod_cast i.isLt
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [Nat.cast_add]
    linarith only [hi,h₁,h₄,mul_le_mul_of_nonneg_left ht hN.le]
  refine ⟨fun i => ⟨b+i.val,h₆ i⟩,?_,?_⟩
  · intro i j he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  intro i
  change dist (((b+i.val:ℕ):ℝ)/N) x < δ
  rw [Real.dist_eq,abs_lt,Nat.cast_add,lt_sub_iff_add_lt,sub_lt_iff_lt_add,
    lt_div_iff₀ hN,div_lt_iff₀ hN]
  have hi : (i.val:ℝ) < ((N/K:ℕ):ℝ) := by exact_mod_cast i.isLt
  constructor <;> linarith only [hi,h₁,h₂,h₄,h₅,Nat.cast_nonneg (α:=ℝ) i.val]

lemma strict_unit {z : Par} (h : z ∈ strict) :
    (0 < z.1 ∧ z.1 < 1) ∧ (0 < z.2.1 ∧ z.2.1 < 1) ∧
    (0 < z.2.2.1 ∧ z.2.2.1 < 1) ∧ (0 < z.2.2.2 ∧ z.2.2.2 < 1) := by
  obtain ⟨hs,_,hu,hv⟩ := strict_info h
  unfold Valid at hs
  exact ⟨⟨hs.u0,hu⟩,⟨hs.v0,hv⟩,⟨hs.p0,hs.ceilings.2.2.1⟩,⟨hs.q0,hs.ceilings.2.2.2⟩⟩

theorem grid_many {U : Set Par} (ho : IsOpen U) (hne : (U ∩ strict).Nonempty) :
    ∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, K ≤ N → (N/K)^4 ≤ count N U := by
  classical
  obtain ⟨z,hz,hv⟩ := hne
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp ho z hz
  obtain ⟨h1,h2,h3,h4⟩ := strict_unit hv
  let δ := min r (min (1-z.1) (min (1-z.2.1) (min (1-z.2.2.1) (1-z.2.2.2))))
  have ht : 0 < δ := lt_min hr (lt_min (sub_pos.mpr h1.2) (lt_min (sub_pos.mpr h2.2)
    (lt_min (sub_pos.mpr h3.2) (sub_pos.mpr h4.2))))
  have he : δ ≤ r ∧ δ ≤ 1-z.1 ∧ δ ≤ 1-z.2.1 ∧ δ ≤ 1-z.2.2.1 ∧ δ ≤ 1-z.2.2.2 := by
    simpa only [le_min_iff] using
      (show δ ≤ min r (min (1-z.1) (min (1-z.2.1) (min (1-z.2.2.1) (1-z.2.2.2)))) from le_rfl)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt ht
  let K := n+1
  have hk : 0 < K := Nat.succ_pos _
  have hd : 1/(K:ℝ) < δ := by simpa [K] using hn
  refine ⟨K,hk,?_⟩
  intro N hN
  obtain ⟨a,ha,ea⟩ := block h1.1.le he.2.1 hd hk hN
  obtain ⟨b,hb,eb⟩ := block h2.1.le he.2.2.1 hd hk hN
  obtain ⟨c,hc,ec⟩ := block h3.1.le he.2.2.2.1 hd hk hN
  obtain ⟨d,hd',ed⟩ := block h4.1.le he.2.2.2.2 hd hk hN
  let f : Grid (N/K) → Grid N := Prod.map a (Prod.map b (Prod.map c d))
  have hh : Function.Injective f := ha.prodMap (hb.prodMap (hc.prodMap hd'))
  have hcard : (N/K)^4 = (Finset.univ : Finset (Grid (N/K))).card := by
    simp only [Finset.card_univ,Grid,Fintype.card_prod,Fintype.card_fin]
    ring
  rw [hcard]
  apply Finset.card_le_card_of_injOn f _ hh.injOn
  intro j _
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,hsub ?_⟩
  simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  exact ⟨(ea j.1).trans_le he.1,(eb j.2.1).trans_le he.1,(ec j.2.2.1).trans_le he.1,
    (ed j.2.2.2).trans_le he.1⟩

end PentMix.Table.Skip
