import PentagonMean

/- From the author’s earlier pentagon geometry. Positive ordered minors
give the five extreme points and a point in the interior. -/
noncomputable section
open Set
namespace PentMix.Table
variable {P : Set E} {a b c d e : E}

lemma diagonal_inside (hp : Convex ℝ P) (ha : a ∈ P) (hb : b ∈ P)
    (hc : c ∈ P) (hd : d ∈ P)
    (p : 0 < det a b c) (q : 0 < det a c d)
    {t : ℝ} (ht : 0 < t) (hu : t < 1) : blend a c t ∈ interior P := by
  let H (u v : E) := {x | 0 < det u v x}
  have ho (u v : E) : IsOpen (H u v) :=
    isOpen_lt continuous_const (by unfold det; fun_prop : Continuous (det u v))
  let U := H a b ∩ H b c ∩ H c d ∩ H d a
  have hopen : IsOpen U := (((ho a b).inter (ho b c)).inter (ho c d)).inter (ho d a)
  have hcell {u v w : E} (hu : u ∈ P) (hv : v ∈ P) (hw : w ∈ P) :
      cell u v w ⊆ P := by
    rintro _ ⟨z,hz,rfl⟩
    exact pt_mem hp hu hv hw hz
  have hsub : U ⊆ P := by
    rintro x ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
    rcases le_total 0 (det a c x) with h|h
    · exact hcell ha hc hd ((cell_pos q).mpr ⟨h₃.le,h₄.le,h⟩)
    · exact hcell ha hb hc ((cell_pos p).mpr
        ⟨h₂.le,by rw [det_swap a c x]; exact neg_nonneg.mpr h,h₁.le⟩)
  apply interior_maximal hsub hopen
  have eq (u v : E) : det u v (blend a c t) =
      t * det u v a + (1-t) * det u v c := det_combo _ _ _ _ _ _ (by ring)
  have h₁ (u v : E) : det u v u = 0 := by simp [det]
  have h₂ (u v : E) : det u v v = 0 := by simp [det]
  have hk := sub_pos.mpr hu
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · change 0 < det a b _
    rw [eq,h₁,mul_zero,zero_add]
    exact mul_pos hk p
  · change 0 < det b c _
    rw [eq,h₂,mul_zero,add_zero,det_next]
    exact mul_pos ht p
  · change 0 < det c d _
    rw [eq,h₁,mul_zero,add_zero,det_next]
    exact mul_pos ht q
  · change 0 < det d a _
    rw [eq,h₂,mul_zero,zero_add,det_next c d a,det_next a c d]
    exact mul_pos hk q
def hull5 (a b c d e : E) : Set E := convexHull ℝ {a,b,c,d,e}

structure CCW (a b c d e : E) : Prop where
  abc : 0 < det a b c
  abd : 0 < det a b d
  abe : 0 < det a b e
  acd : 0 < det a c d
  ace : 0 < det a c e
  ade : 0 < det a d e
  bcd : 0 < det b c d
  bce : 0 < det b c e
  bde : 0 < det b d e
  cde : 0 < det c d e

lemma CCW.next (h : CCW a b c d e) : CCW b c d e a := by
  have rot (x y : E) (hp : 0 < det a x y) : 0 < det x y a := by rwa [det_next]
  exact ⟨h.bcd,h.bce,rot _ _ h.abc,h.bde,rot _ _ h.abd,rot _ _ h.abe,
    h.cde,rot _ _ h.acd,rot _ _ h.ace,rot _ _ h.ade⟩

lemma hull5_next (a b c d e : E) : hull5 b c d e a = hull5 a b c d e := by
  unfold hull5
  congr 1
  ext x
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

lemma CCW.left (h : CCW a b c d e) {x : E} (hx : x ∈ hull5 a b c d e) :
    0 ≤ det a b x := by
  have hsub : ({a,b,c,d,e} : Set E) ⊆ {p | 0 ≤ det a b p} := by
    intro p hp
    simp only [mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · simp [det]
    · simp [det]
    · exact h.abc.le
    · exact h.abd.le
    · exact h.abe.le
  have hc : Convex ℝ {p | 0 ≤ det a b p} := by
    intro y hy z hz u v hu hv huv
    change 0 ≤ det a b (u • y + v • z)
    rw [det_combo _ _ _ _ _ _ huv]
    exact add_nonneg (mul_nonneg hu hy) (mul_nonneg hv hz)
  exact convexHull_min hsub hc hx

lemma CCW.extreme (h : CCW a b c d e) : a ∈ (hull5 a b c d e).extremePoints ℝ := by
  refine ⟨subset_convexHull ℝ _ (by simp), ?_⟩
  rintro x hx y hy ⟨u,v,hu,hv,he,hxy⟩
  have forced (r s : E) (ht : ∀ z ∈ hull5 a b c d e, 0 ≤ det r s z)
      (hz : det r s a = 0) : det r s x = 0 := by
    have hh := det_combo r s x y u v he
    rw [hxy,hz] at hh
    apply le_antisymm _ (ht _ hx)
    by_contra! k
    linarith only [hh,mul_pos hu k,mul_nonneg hv.le (ht _ hy)]
  have hx₁ := forced a b (fun _ hz => h.left hz) (by simp [det])
  have hx₂ := forced e a (fun _ hz => h.next.next.next.next.left
    (by rw [hull5_next,hull5_next,hull5_next,hull5_next]; exact hz)) (by simp [det])
  have hd := det_split a b e x
  rw [hx₁,hx₂,add_zero,add_zero] at hd
  ext i
  have hi := det_coords a b e x i
  rw [hx₁,hx₂,hd,zero_mul,zero_mul,add_zero,add_zero] at hi
  exact mul_left_cancel₀ h.abe.ne' hi.symm

theorem CCW.cycle (h : CCW a b c d e) : Cycle (hull5 a b c d e) a b c d e := by
  refine ⟨?_,h.abc,h.abd,h.abe,h.acd,h.ace,h.ade,h.bcd,h.bce,h.bde,h.cde⟩
  apply Subset.antisymm extremePoints_convexHull_subset
  intro x hx
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact h.extreme
  · have k := h.next.extreme
    rw [hull5_next] at k
    exact k
  · have k := h.next.next.extreme
    rw [hull5_next,hull5_next] at k
    exact k
  · have k := h.next.next.next.extreme
    rw [hull5_next,hull5_next,hull5_next] at k
    exact k
  · have k := h.next.next.next.next.extreme
    rw [hull5_next,hull5_next,hull5_next,hull5_next] at k
    exact k

theorem CCW.isPentagon (h : CCW a b c d e) : IsPentagon (hull5 a b c d e) := by
  have hf : ({a,b,c,d,e} : Set E).Finite := by simp
  have hc := h.cycle
  have hn {x y z : E} (k : 0 < det x y z) : x ≠ y := by
    rintro rfl
    simp [det] at k
  have hr (x y z : E) (k : 0 < det x y z) : x ≠ z := by
    rintro rfl
    simp [det] at k
  have hp : Convex ℝ (hull5 a b c d e) := convex_convexHull ℝ _
  refine ⟨hf.isCompact_convexHull ℝ,hp,?_,?_⟩
  · exact ⟨_,diagonal_inside hp hc.mem hc.next.mem hc.next.next.mem hc.next.next.next.mem
      h.abc h.acd (t := 1/2) (by norm_num) (by norm_num)⟩
  · rw [hc.vertices]
    have ha : a ∉ ({b,c,d,e} : Set E) := by
      simp [hn h.abc,hr _ _ _ h.abc,hr _ _ _ h.abd,hr _ _ _ h.abe]
    rw [ncard_insert_of_notMem ha]
    have hde : d ≠ e := hn h.next.next.next.abc
    have hh : ({b,c,d,e} : Set E).ncard = 4 := ncard_eq_four.mpr
      ⟨b,c,d,e,hn h.bcd,hr _ _ _ h.bcd,hr _ _ _ h.bce,hn h.cde,hr _ _ _ h.cde,hde,rfl⟩
    rw [hh]

end PentMix.Table
