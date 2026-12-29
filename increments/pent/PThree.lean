import PRound
import GridReduction

/- A geometric condition for the five-copy branch. Its negation is
necessary for failure, with one three-point configuration and no
unbounded resolution or function parameter. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Pair
variable {P : Set E} {A : Finset E} {a b c s t r : E}

def Available (P : Set E) (A : Finset E) (s : E) :=
  ∃ p : Fin 3 → E, (∀ i, p i ∈ A) ∧ sumFor P p = s

lemma avail (P : Set E) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    Available P A (triple P a b c) := by
  refine ⟨![a,b,c],?_,?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    exact hc
  rw [sumFor,Fin.sum_univ_three]
  rfl

lemma Trio.available (h : Trio P a b c s t r) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    ∀ z ∈ ({s,t,r} : Set E), Available P A z := by
  have h₁ := avail P ha hb hc
  have h₂ := avail P hb hb hc
  have h₃ := avail P hc hb hc
  have h₄ := avail P ha hc hc
  have h₅ := avail P hb hc hc
  have h₆ := avail P hc hc hc
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals
    intro z hz
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl <;> assumption

def Crowded (P : Set E) (s t r : E) :=
  ∀ x ∈ ({s,t,r} : Set E), ∀ y ∈ ({s,t,r} : Set E),
    5 * paired P x y < 2*volume.real P

def Config (P : Set E) :=
  ∃ a b c u v w, Aligned P a b c u v w ∧
    ∃ s t r, Trio P a b c s t r ∧ Encloses P s t r ∧ Crowded P s t r

theorem five_forces (hp : IsPentagon P) (hf : ¬ Published P 5) : Config P := by
  have he : ¬ Mix P (3+2) := fun H => hf ((published_iff hp 5).mpr H)
  obtain ⟨A,f,M,hg⟩ := gap hp he
  obtain ⟨a,ha,b,hb,c,hc,u,v,w,ht⟩ := sort hg.pts
  obtain ⟨s,t,r,hT,hs⟩ := ht.trio
  have hm := hT.available ha hb hc
  refine ⟨a,b,c,u,v,w,ht,s,t,r,hT,hs,?_⟩
  intro x hx y hy
  obtain ⟨p,hp',rfl⟩ := hm x hx
  obtain ⟨q,hq',rfl⟩ := hm y hy
  have h := hg.thin.pair hp hp' hq'
  norm_num at h
  exact h

theorem no_config (hp : IsPentagon P) (h : ¬ Config P) : Published P 5 :=
  Classical.byContradiction fun hn => h (five_forces hp hn)

open Table Table.Local Table.Skip

/-- All previous reductions remain available at the same time. The
five-copy count acquires an additional obstruction. -/
def candidate (n : ℕ) (z : Par) :=
  z ∈ strict ∧ ¬ surveyed n z ∧ (n = 5 → Config (body z))

theorem failed_candidate {n : ℕ} (hn : 3 ≤ n) {z : Par} (h : z ∈ bad n) :
    candidate n z := by
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨hp,hf⟩ := genuine h
  refine ⟨h.1,?_,?_⟩
  · intro ht
    apply hf
    rcases ht with hs|hs|⟨rfl,hs⟩|⟨rfl,hs⟩
    · exact (published_iff hp _).mpr (hs.mix (Shape.ccw (strict_info h.1).1))
    · exact hs.every hn
    · exact hs.published
    unfold UncoveredFive at hs
    push Not at hs
    obtain ⟨a,b,c,d,e,hc,hx⟩ := hs
    by_cases hr : a+b+c+d+e=5 • centroid (body z)
    · exact five_of_vertex_average hp hc hr
    exact feasible_five hp hc (hx hr)
  rintro rfl
  exact five_forces hp hf

theorem all_iff_candidates :
    AllPentagons ↔ ∀ n : ℕ, 3 ≤ n → n ≤ 5 → ∀ z, candidate n z → Published (body z) n := by
  constructor
  · intro h n hn _ z hz
    have hp := isPentagon (strict_info hz.1).1
    exact (published_iff hp n).mpr (all_iff.mp h _ hp n hn)
  intro h
  by_contra hf
  obtain ⟨n,hn,hm,z,hz⟩ := open_failure.mp hf
  have _ : NeZero n := ⟨by omega⟩
  exact (genuine hz).2 (h n hn hm z (failed_candidate hn hz))

theorem sparse_candidates (h : ∀ n : ℕ, 3 ≤ n → n ≤ 5 → Sparse {z | candidate n z}) :
    AllPentagons := by
  apply grid_iff.mpr
  intro n hn hm K hK
  obtain ⟨N,hN,ht⟩ := h n hn hm K hK
  exact ⟨N,hN,(count_mono (fun _ hz => failed_candidate hn hz) N).trans_lt ht⟩

end PentMix.Pair
