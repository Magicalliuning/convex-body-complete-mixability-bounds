import RimCriterion

/-! Boundary membership by one of five tight determinant inequalities. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace PentMix.Table.Rim

variable {P : Set E} {p : Fin 5 → E} {x a b c d e : E}

def turn : Fin 5 → Fin 5 := ![1,2,3,4,0]
def dir (p : Fin 5 → E) (i : Fin 5) := p (turn i) - p i
def edge (p : Fin 5 → E) (i : Fin 5) (x : E) := det (p i) (p (turn i)) x
def cross (a b : E) := det 0 a b

lemma edge_cont (p : Fin 5 → E) (i : Fin 5) : Continuous (edge p i) := by
  unfold edge det
  fun_prop

lemma cross_flip (a b : E) : cross a b = -cross b a := by simp [cross,det]

lemma edge_move (p : Fin 5 → E) (i : Fin 5) (x v : E) (t : ℝ) :
    edge p i (x+t • v) = edge p i x + t * cross (dir p i) v := by
  simp only [edge,dir,cross,det,PiLp.zero_apply,PiLp.sub_apply,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul]
  ring

lemma side (h : ordered P p) (i : Fin 5) :
    ∃ c d e, Cycle P (p i) (p (turn i)) c d e := by
  fin_cases i
  · exact ⟨_,_,_,h⟩
  · exact ⟨_,_,_,h.next⟩
  · exact ⟨_,_,_,h.next.next⟩
  · exact ⟨_,_,_,h.next.next.next⟩
  · exact ⟨_,_,_,h.next.next.next.next⟩

lemma dir_ne (h : ordered P p) (i : Fin 5) : dir p i ≠ 0 := by
  obtain ⟨c,d,e,hc⟩ := side h i
  intro he
  have h₀ : p (turn i) = p i := sub_eq_zero.mp he
  have ht := hc.abc
  rw [h₀] at ht
  simp [det] at ht

lemma sides_iff (hp : IsPentagon P) (h : ordered P p) :
    x ∈ P ↔ ∀ i, 0 ≤ edge p i x := by
  constructor
  · intro hx i
    obtain ⟨_,_,_,hc⟩ := side h i
    exact hc.left hp hx
  intro H
  have hmem {u v w : E} (hu : u ∈ P) (hv : v ∈ P) (hw : w ∈ P)
      (hd : 0 < det u v w) (hx : 0 ≤ det v w x ∧ 0 ≤ det w u x ∧ 0 ≤ det u v x) :
      x ∈ P := by
    obtain ⟨q,hq,he⟩ := (cell_pos hd).mpr hx
    exact he ▸ pt_mem hp.2.1 hu hv hw hq
  rcases le_total (det (p 0) (p 2) x) 0 with ha|ha
  · exact hmem h.mem h.next.mem h.next.next.mem h.abc
      ⟨H 1,by rw [det_swap]; exact neg_nonneg.mpr ha,H 0⟩
  rcases le_total (det (p 0) (p 3) x) 0 with hb|hb
  · exact hmem h.mem h.next.next.mem h.next.next.next.mem h.acd
      ⟨H 2,by rw [det_swap]; exact neg_nonneg.mpr hb,ha⟩
  exact hmem h.mem h.next.next.next.mem h.next.next.next.next.mem h.ade ⟨H 3,H 4,hb⟩

lemma tight (hp : IsPentagon P) (h : ordered P p) (hx : x ∈ frontier P) :
    ∃ i, edge p i x = 0 := by
  have hm : x ∈ P := hp.1.isClosed.frontier_subset hx
  by_contra! ht
  have h₀ : ∀ i, 0 < edge p i x := fun i =>
    lt_of_le_of_ne ((sides_iff hp h).mp hm i) (ht i).symm
  apply hx.2
  apply mem_interior_iff_mem_nhds.mpr
  have hk : ∀ᶠ y in 𝓝 x, ∀ i, 0 < edge p i y := by
    rw [Filter.eventually_all]
    exact fun i => continuousAt_const.eventually_lt (edge_cont p i).continuousAt (h₀ i)
  exact hk.mono fun y hy => (sides_iff hp h).mpr fun i => (hy i).le

lemma on_frontier (hp : IsPentagon P) (h : ordered P p) (hx : x ∈ P)
    (i : Fin 5) (he : edge p i x = 0) : x ∈ frontier P := by
  refine ⟨subset_closure hx,fun hi => ?_⟩
  obtain ⟨c,d,e,hc⟩ := side h i
  obtain ⟨r,hr,hx'⟩ := Chord.small_step hi (p i-c)
  have ht := (sides_iff hp h).mp hx' i
  have hw : cross (dir p i) (p i-c) = -det (p i) (p (turn i)) c := by
    simp only [dir,cross,det,PiLp.sub_apply,PiLp.zero_apply]
    ring
  rw [edge_move,he,hw,zero_add,mul_neg] at ht
  exact (mul_pos hr hc.abc).not_ge (neg_nonneg.mp ht)

lemma vertex_boundary (hp : IsPentagon P) (h : ordered P p) (i : Fin 5) :
    p i ∈ frontier P := by
  obtain ⟨_,_,_,hc⟩ := side h i
  exact on_frontier hp h hc.mem i (by simp [edge,det])

end PentMix.Table.Rim
