import Grid

/- A single count and a single dual test work on a positive proportion
of every sufficiently fine grid whenever a counterexample exists. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Skip
open Local
variable {n : ℕ} {z : Par} {f : C(E,ℝ)}

def excludes (n : ℕ) (f : C(E,ℝ)) : Set Par :=
  strict ∩ ({z | integral f z < 0} ∩ (low n f)ᶜ)

lemma open_excludes (n : ℕ) (f : C(E,ℝ)) : IsOpen (excludes n f) :=
  isOpen_strict.inter ((isOpen_lt (cont_integral f) continuous_const).inter
    (closed_low n f).isOpen_compl)

lemma excludes_bad : excludes n f ⊆ bad n := by
  rintro z ⟨hs,hn,ht⟩
  refine ⟨hs,?_⟩
  intro H
  rcases mem_iInter.mp H f with he|he
  · exact (show integral f z < 0 from hn).not_ge he
  exact ht he

lemma common_test (h : z ∈ bad n) : ∃ f, z ∈ excludes n f := by
  have hf : ¬ ∀ f : C(E,ℝ), 0 ≤ integral f z ∨ z ∈ low n f :=
    fun hf => h.2 (mem_iInter.mpr hf)
  push Not at hf
  obtain ⟨f,hn,ht⟩ := hf
  exact ⟨f,h.1,hn,ht⟩

theorem strict_violation [NeZero n] (h : z ∈ excludes n f) :
    IsPentagon (body z) ∧ ¬ Published (body z) n ∧
    (∫ x, f x ∂uniformOn (body z)) < 0 ∧
    ∀ x ∈ Dual.slice n (body z) (n • centroid (body z)), 0 < ∑ i, f (x i) := by
  have hv := (strict_info h.1).1
  obtain ⟨hp,hf⟩ := genuine (excludes_bad h)
  refine ⟨hp,hf,?_,?_⟩
  · rw [uniform_mean hv]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (real_area_pos hv)) h.2.1
  intro x hx
  exact lt_of_not_ge fun hn => h.2.2 ((low_iff hv _ _).mpr ⟨x,hx,hn⟩)

def Many (U : Set Par) := ∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, K ≤ N → (N/K)^4 ≤ count N U

lemma Many.nonempty {U : Set Par} (h : Many U) : U.Nonempty := by
  obtain ⟨K,hk,hu⟩ := h
  exact count_zero (lt_of_lt_of_le (pow_pos (Nat.div_pos le_rfl hk) 4) (hu K le_rfl))

theorem frequent_counterexample : ¬ AllPentagons ↔
    ∃ n : ℕ, 3 ≤ n ∧ n ≤ 5 ∧ ∃ f : C(E,ℝ), Many (excludes n f) := by
  rw [open_failure]
  constructor
  · rintro ⟨n,hn,hm,z,hz⟩
    obtain ⟨f,hf⟩ := common_test hz
    exact ⟨n,hn,hm,f,grid_many (open_excludes n f) ⟨z,hf,hz.1⟩⟩
  rintro ⟨n,hn,hm,f,h⟩
  obtain ⟨z,hz⟩ := h.nonempty
  exact ⟨n,hn,hm,z,excludes_bad hz⟩

def Sparse (U : Set Par) :=
  ∀ K : ℕ, 0 < K → ∃ N : ℕ, K ≤ N ∧ count N U < (N/K)^4

lemma sparse_iff (U : Set Par) : Sparse U ↔ ¬ Many U := by
  unfold Sparse Many
  push Not
  rfl

theorem grid_iff : AllPentagons ↔ ∀ n : ℕ, 3 ≤ n → n ≤ 5 → Sparse (bad n) := by
  rw [← not_iff_not,open_failure]
  simp only [sparse_iff, not_forall,not_not]
  constructor
  · rintro ⟨n,hn,hm,z,hz⟩
    exact ⟨n,hn,hm,grid_many (open_bad n) ⟨z,hz,hz.1⟩⟩
  rintro ⟨n,hn,hm,h⟩
  exact ⟨n,hn,hm,h.nonempty⟩

/-- Any sufficient test is allowed to leave a sparse set uncovered. -/
theorem sparse_sufficient (T : ℕ → Par → Prop)
    (sound : ∀ n : ℕ, 3 ≤ n → n ≤ 5 → ∀ z ∈ strict, T n z → Published (body z) n)
    (few : ∀ n : ℕ, 3 ≤ n → n ≤ 5 → Sparse {z | z ∈ strict ∧ ¬ T n z}) : AllPentagons := by
  apply grid_iff.mpr
  intro n hn hm K hK
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨N,hN,ht⟩ := few n hn hm K hK
  refine ⟨N,hN,lt_of_le_of_lt (count_mono ?_ _) ht⟩
  intro z hz
  exact ⟨hz.1,fun h => (genuine hz).2 (sound n hn hm z hz.1 h)⟩

def surveyed (n : ℕ) (z : Par) :=
  Pass (node z) n ∨ Covered (body z) ∨
    (n = 4 ∧ Level.HasCuts (body z)) ∨ (n = 5 ∧ ¬ UncoveredFive (body z))

theorem sparse_tests
    (few : ∀ n : ℕ, 3 ≤ n → n ≤ 5 → Sparse {z | z ∈ strict ∧ ¬ surveyed n z}) :
    AllPentagons := by
  apply sparse_sufficient surveyed _ few
  intro n hn _ z hz h
  have _ : NeZero n := ⟨by omega⟩
  have hv := (strict_info hz).1
  have hp := isPentagon hv
  rcases h with ha|hb|⟨rfl,hc⟩|⟨rfl,hd⟩
  · exact (published_iff hp n).mpr (ha.mix (Shape.ccw hv))
  · exact hb.every hn
  · exact hc.published
  unfold UncoveredFive at hd
  push Not at hd
  obtain ⟨a,b,c,d,e,hc,hx⟩ := hd
  by_cases hs : a+b+c+d+e=5 • centroid (body z)
  · exact five_of_vertex_average hp hc hs
  exact feasible_five hp hc (hx hs)

end PentMix.Table.Skip
