import RimEuclidean

/- Compactness in dimension two, via Carathéodory and iterated joins. -/
noncomputable section
open Set MeasureTheory
namespace PlanarReserve

def chords (S : Set E) : ℕ → Set E
  | 0 => S
  | n+1 => (fun z : ℝ × E × E => z.1 • z.2.1 + (1-z.1) • z.2.2) ''
      (Icc 0 1 ×ˢ S ×ˢ chords S n)

variable {S : Set E}

theorem chords_compact (hS : IsCompact S) (n : ℕ) : IsCompact (chords S n) := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    rw [chords]
    exact (isCompact_Icc.prod (hS.prod ih)).image (by fun_prop)

theorem chords_add {n : ℕ} {x y : E} (hx : x ∈ S) (hy : y ∈ chords S n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) :
    a • x + b • y ∈ chords S (n+1) :=
  ⟨(a,x,y),⟨⟨ha,by linarith⟩,hx,hy⟩,by
    change a • x + (1-a) • y = _
    rw [show 1-a=b by linarith]⟩

theorem sub_chords (n : ℕ) : S ⊆ chords S n := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    intro x hx
    simpa using chords_add hx (ih hx) (a := 1) (b := 0) zero_le_one le_rfl (by norm_num)

theorem chords_sub (n : ℕ) : chords S n ⊆ convexHull ℝ S := by
  induction n with
  | zero => exact subset_convexHull ℝ S
  | succ n ih =>
    rintro _ ⟨⟨a,x,y⟩,⟨⟨ha,ha'⟩,hx,hy⟩,rfl⟩
    exact convex_convexHull ℝ S (subset_convexHull ℝ S hx) (ih hy) ha
      (sub_nonneg.mpr ha') (by simp)

theorem finite_chords (s : Finset E) (hs : (s : Set E) ⊆ S) (n : ℕ) (hn : s.card ≤ n) :
    convexHull ℝ (s : Set E) ⊆ chords S n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.coe_insert] at hs ⊢
    have h := insert_subset_iff.mp hs
    rcases s.eq_empty_or_nonempty with h0|hne
    · simpa [h0] using sub_chords n h.1
    rw [Finset.card_insert_of_notMem hx] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [convexHull_insert (Finset.coe_nonempty.mpr hne)]
      intro z hz
      obtain ⟨w,hw,y,hy,a,b,ha,hb,he,rfl⟩ := mem_convexJoin.mp hz
      rw [mem_singleton_iff] at hw
      subst w
      exact chords_add h.1 (ih h.2 n (by omega) hy) ha hb he

theorem plane_card {ι : Type} [Fintype ι] {v : ι → E} (ha : AffineIndependent ℝ v) :
    Fintype.card ι ≤ 3 := by
  have h := ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  simpa only [E,finrank_euclideanSpace_fin] using h

theorem compact_hull (hS : IsCompact S) : IsCompact (convexHull ℝ S) := by
  suffices h : convexHull ℝ S = chords S 3 by rw [h]; exact chords_compact hS _
  refine Subset.antisymm ?_ (chords_sub _)
  intro x hx
  rw [convexHull_eq_union] at hx
  simp only [mem_iUnion,exists_prop] at hx
  obtain ⟨s,hs,ha,hx⟩ := hx
  exact finite_chords s hs 3 (by simpa only [Fintype.card_coe] using plane_card ha) hx

end PlanarReserve
