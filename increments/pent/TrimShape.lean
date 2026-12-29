import OutsideMean
import StripCap
import HitBound

/- Unit triangle with its two nonzero coordinate corners trimmed.
The three selected contacts are a, b and j. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Trim
open Pair LocalAreas

def V (x y : ℝ) : E := WithLp.toLp 2 ![x,y]
def a := V 0 0
def b := V (31/32) 0
def c := V (31/32) (1/32)
def d := V (1/32) (31/32)
def e := V 0 (31/32)
def u := V (2715/8176) (5941/16352)
def v := V (5941/16352) (2715/8176)
def m : ℝ := 10891/32704
def j := V 0 (2*m)
def K := hull5 a b c d e

lemma ordered : CCW a b c d e := by
  constructor <;> norm_num [a,b,c,d,e,V,det]

lemma pent : IsPentagon K := ordered.isPentagon

lemma mean : centroid K = V (10891/32704) (10891/32704) := by
  ext i
  have he := ordered.cycle.mean pent i
  change twice a b c d e * (3 * centroid K i) = _ at he
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
    norm_num [twice,det,a,b,c,d,e,V] at he ⊢ <;> linarith

lemma area : volume.real K = 511/1024 := by
  rw [K,ordered.cycle.area pent,S_area]
  norm_num [twice,det,a,b,c,d,e,V]

lemma in_triangle {p : E} (h : 0 ≤ det b e p ∧ 0 ≤ det e a p ∧ 0 ≤ det a b p) :
    p ∈ K := by
  have ho := ordered.cycle
  exact subset_triangle pent.2.1 ho.mem ho.next.mem ho.next.next.next.next.mem
    ((cell_pos ho.abe).mpr h)

lemma extra : u ∈ K ∧ v ∈ K := by
  constructor <;> apply in_triangle <;> norm_num [det,u,v,a,b,e,V]

lemma edges {p : E} (hp : p ∈ K) : 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0+p 1 ≤ 1 ∧ p 1 ≤ 31/32 := by
  have h := ordered.cycle
  have h₁ := h.left pent hp
  have h₂ := h.next.next.left pent hp
  have h₃ := h.next.next.next.left pent hp
  have h₄ := h.next.next.next.next.left pent hp
  norm_num [det,a,b,c,d,e,V] at h₁ h₂ h₃ h₄
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

open Classical in
def A : Finset E := {a,b,j}

lemma independent : AffineIndependent ℝ ![a,b,j] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hs he i
  rw [Finset.weightedVSub_eq_linear_combination _ hs,Fin.sum_univ_three] at he
  rw [Fin.sum_univ_three] at hs
  change w 0 • a + w 1 • b + w 2 • j = 0 at he
  have hx := congrArg (fun p : E => p 0) he
  have hy := congrArg (fun p : E => p 1) he
  norm_num [a,b,j,m,V,PiLp.smul_apply,PiLp.add_apply] at hx hy
  fin_cases i <;> dsimp <;> linarith only [hx,hy,hs]

lemma contacts : Contacts K A := by
  classical
  have ha : a ∈ A := by simp [A]
  have hb : b ∈ A := by simp [A]
  have hc : j ∈ A := by simp [A]
  constructor
  · intro p hp
    change p ∈ A at hp
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with h|h|h <;> subst p
    · exact ordered.cycle.mem
    · exact ordered.cycle.next.mem
    apply in_triangle
    norm_num [det,a,b,e,j,m,V]
  · have ht : V (m*32/31) (1/2) ∈ S := by norm_num [S,V,m]
    have hv := pt_mem (convex_convexHull ℝ (A:Set E))
      (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb) (subset_convexHull ℝ _ hc) ht
    rw [mean]
    convert hv using 1
    ext i
    fin_cases i <;> norm_num [pt,V,m,a,b,j,PiLp.smul_apply,PiLp.add_apply]
  · have he : range ![a,b,j] = (A:Set E) := by
      ext x
      simp [A,Matrix.range_cons,Matrix.range_empty]
      tauto
    have hi := independent.range
    rw [he] at hi
    exact hi
  unfold A
  exact (Finset.card_insert_le _ _).trans (by
    have h := Finset.card_insert_le b ({j} : Finset E)
    rw [Finset.card_singleton] at h
    omega)

end PentMix.Table.Trim
