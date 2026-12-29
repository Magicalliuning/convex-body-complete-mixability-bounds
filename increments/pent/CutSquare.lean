import BoxAreas

/- A cut square with three affinely independent contacts spanning its
area centroid. Three allowed reflection sums lead to equal local areas. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.LocalAreas.Example
open Normalize Pair

def O := xy 0 0
def U := xy 1 0
def V := xy 1 (1/2)
def W := xy (1/2) 1
def Y := xy 0 1
def P := hull5 O U V W Y

lemma order : CCW O U V W Y := by
  constructor <;> norm_num [det,O,U,V,W,Y,xy]

lemma pent : IsPentagon P := order.isPentagon

lemma massP : volume.real P = 7/8 := by
  rw [P,order.cycle.area pent,S_area]
  norm_num [twice,det,O,U,V,W,Y,xy]

lemma meanP : centroid P = xy (19/42) (19/42) := by
  ext i
  fin_cases i
  · have h := order.cycle.mean pent 0
    change centroid (hull5 O U V W Y) 0 = 19/42
    norm_num [twice,det,O,U,V,W,Y,xy] at h ⊢
    linarith
  have h := order.cycle.mean pent 1
  change centroid (hull5 O U V W Y) 1 = 19/42
  norm_num [twice,det,O,U,V,W,Y,xy] at h ⊢
  linarith

lemma bounds {p : E} (hp : p ∈ P) : 0 ≤ p 0 ∧ 0 ≤ p 1 := by
  have h := order.cycle.left pent hp
  have k := order.cycle.next.next.next.next.left pent hp
  norm_num [det,O,U,Y,xy] at h k
  exact ⟨by linarith,by linarith⟩

lemma inside {p : E} (hx : p 0 ∈ Icc (0:ℝ) 1) (hy : p 1 ∈ Icc (0:ℝ) 1)
    (hs : p 0+p 1 ≤ 3/2) : p ∈ P := by
  have h := order.cycle
  have tri {a b : E} (ha : a ∈ P) (hb : b ∈ P) (hd : 0 < det O a b)
      (ht : 0 ≤ det a b p ∧ 0 ≤ det b O p ∧ 0 ≤ det O a p) : p ∈ P := by
    obtain ⟨q,hq,rfl⟩ := (cell_pos hd).mpr ht
    exact pt_mem pent.2.1 h.mem ha hb hq
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  by_cases ht : p 1 ≤ p 0/2
  · apply tri h.next.mem h.next.next.mem h.abc
    norm_num [det,O,U,V,xy]
    refine ⟨?_,?_,?_⟩ <;> linarith
  by_cases hv : p 0 ≤ p 1/2
  · apply tri h.next.next.next.mem h.next.next.next.next.mem h.ade
    norm_num [det,O,W,Y,xy]
    refine ⟨?_,?_,?_⟩ <;> linarith
  apply tri h.next.next.mem h.next.next.next.mem h.acd
  norm_num [det,O,V,W,xy]
  constructor
  · linarith
  constructor <;> linarith

lemma rectangle (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) (hs : a+b ≤ 3/2) :
    lens P (xy a b) = box a b := by
  ext p
  change (p ∈ P ∧ xy a b-p ∈ P) ↔ p 0 ∈ Icc 0 a ∧ p 1 ∈ Icc 0 b
  constructor
  · rintro ⟨h,k⟩
    have h' := bounds h
    have k' := bounds k
    change 0 ≤ a-p 0 ∧ 0 ≤ b-p 1 at k'
    exact ⟨⟨h'.1,sub_nonneg.mp k'.1⟩,h'.2,sub_nonneg.mp k'.2⟩
  rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  refine ⟨inside ⟨h₁,h₂.trans ha⟩ ⟨h₃,h₄.trans hb⟩ (by linarith),?_⟩
  apply inside
  · change a-p 0 ∈ Icc (0:ℝ) 1
    exact ⟨by linarith,by linarith⟩
  · change b-p 1 ∈ Icc (0:ℝ) 1
    exact ⟨by linarith,by linarith⟩
  change a-p 0+(b-p 1) ≤ 3/2
  linarith

def a := xy (169/252) (106/252)
def b := xy (106/252) (232/252)
def c := xy (106/252) (43/252)

open Classical in
def A : Finset E := {a,b,c}

lemma aligned : Aligned P a b c (8/63) (21/63) (34/63) := by
  constructor
  · apply inside <;> norm_num [a,xy]
  · apply inside <;> norm_num [b,xy]
  · apply inside <;> norm_num [c,xy]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  rw [meanP]
  ext i
  fin_cases i <;> norm_num [a,b,c,xy,PiLp.smul_apply,PiLp.add_apply]

lemma independent : AffineIndependent ℝ ![a,b,c] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hs he i
  rw [Finset.weightedVSub_eq_linear_combination _ hs,Fin.sum_univ_three] at he
  rw [Fin.sum_univ_three] at hs
  change w 0 • a + w 1 • b + w 2 • c = 0 at he
  have hx := congrArg (fun p : E => p 0) he
  have hy := congrArg (fun p : E => p 1) he
  norm_num [a,b,c,xy,PiLp.smul_apply,PiLp.add_apply] at hx hy
  fin_cases i <;> dsimp <;> linarith only [hx,hy,hs]

lemma contacts : Contacts P A := by
  classical
  have ha : a ∈ A := by simp [A]
  have hb : b ∈ A := by simp [A]
  have hc : c ∈ A := by simp [A]
  constructor
  · intro x hx
    change x ∈ A at hx
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with h|h|h <;> subst x
    · exact aligned.va
    · exact aligned.vb
    exact aligned.vc
  · have ht : xy (21/63) (34/63) ∈ S := by norm_num [xy,S]
    have hv := pt_mem (convex_convexHull ℝ (A:Set E))
      (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb) (subset_convexHull ℝ _ hc) ht
    rw [← aligned.avg]
    convert hv using 1
    rw [pt]
    change _ = (1-((21/63:ℝ)+34/63)) • a + (21/63:ℝ) • b + (34/63:ℝ) • c
    norm_num
  · have he : range ![a,b,c] = (A:Set E) := by
      ext x
      simp [A,Matrix.range_cons,Matrix.range_empty]
      tauto
    have hi := independent.range
    rw [he] at hi
    exact hi
  unfold A
  exact (Finset.card_insert_le _ _).trans (by
    have h := Finset.card_insert_le b ({c} : Finset E)
    rw [Finset.card_singleton] at h
    omega)

end PentMix.Table.LocalAreas.Example
