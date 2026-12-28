import PentagonMean
import PentagonFlat
import Mathlib.Tactic.LinearCombination

/-! Two columns have the same four nodes. The base of a fan row and
its complementary spoke use all four. The other pair can be oriented
so that both columns are permutations of the nodes. -/
noncomputable section
namespace PentMix.Table.Twin

def tau (h : C(E,ℝ)) (a b c : E) := tri h c a b+tri h c b a
lemma tau_flip (h : C(E,ℝ)) (a b c : E) : tau h b a c = tau h a b c := add_comm _ _

def nj (i : Fin 3) : Fin 3 := ![1,2,0] i
def nk (i : Fin 3) : Fin 3 := ![2,0,1] i

structure Frame (P : Set E) (s : E) (v : Fin 3 → E) (t : E) : Prop where
  pent : IsPentagon P
  vert : ∀ i, v i ∈ P
  tip : t ∈ P
  sum : v 0+v 1+v 2+t=s

variable {P : Set E} {s t : E} {v : Fin 3 → E} {h : C(E,ℝ)}

def Admits (P : Set E) (s : E) (h : C(E,ℝ)) :=
  ∀ p ∈ Dual.slice 4 P s, 0 ≤ ∑ i, h (p i)

lemma mk_slice {x y z w : E} (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (hw : w ∈ P)
    (he : x+y+z+w=s) : ![x,y,z,w] ∈ Dual.slice 4 P s := by
  constructor
  · intro i
    fin_cases i <;> first | exact hx | exact hy | exact hz | exact hw
  · rw [Fin.sum_univ_four]
    exact he

lemma tau_test (hp : IsPentagon P) (ht : Admits P s h)
    {x y z : Fin 4 → E} (hx : x ∈ Dual.slice 4 P s) (hy : y ∈ Dual.slice 4 P s)
    (hz : z ∈ Dual.slice 4 P s) : 0 ≤ ∑ i, tau h (x i) (y i) (z i) := by
  unfold tau
  rw [Finset.sum_add_distrib]
  exact add_nonneg (tri_nonneg hp.2.1 ht hz hx hy) (tri_nonneg hp.2.1 ht hz hy hx)

def base (h : C(E,ℝ)) (v : Fin 3 → E) (z : E) (i : Fin 3) :=
  tau h (v (nj i)) (v (nk i)) z
def ray (h : C(E,ℝ)) (v : Fin 3 → E) (t z : E) (i : Fin 3) :=
  tau h (v i) t z

lemma Frame.unpack (hv : Frame P s v t) (h : C(E,ℝ)) (x y : E)
    {i j : Fin 3} (hne : j ≠ i) :
    ∃ u ∈ P, u+v j+v i+t=s ∧ base h v x i + ray h v t y i =
      tau h (v j) u x + tau h (v i) t y := by
  have hs := hv.sum
  fin_cases i <;> fin_cases j <;> try exact (hne rfl).elim
  · exact ⟨_,hv.vert 2,by rw [← hs]; change v 2+v 1+v 0+t=_; abel,rfl⟩
  · refine ⟨_,hv.vert 1,by rw [← hs]; change v 1+v 2+v 0+t=_; abel,?_⟩
    exact congrArg (· + ray h v t y 0) (tau_flip h (v 2) (v 1) x)
  · refine ⟨_,hv.vert 2,by rw [← hs]; change v 2+v 0+v 1+t=_; abel,?_⟩
    exact congrArg (· + ray h v t y 1) (tau_flip h (v 0) (v 2) x)
  · exact ⟨_,hv.vert 0,by rw [← hs]; change v 0+v 2+v 1+t=_; abel,rfl⟩
  · exact ⟨_,hv.vert 1,by rw [← hs]; change v 1+v 0+v 2+t=_; abel,rfl⟩
  · refine ⟨_,hv.vert 0,by rw [← hs]; change v 0+v 1+v 2+t=_; abel,?_⟩
    exact congrArg (· + ray h v t y 2) (tau_flip h (v 1) (v 0) x)

lemma disjoint (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  revert i j
  decide

lemma Frame.couple (hv : Frame P s v t) (ht : Admits P s h)
    {a b c d : E} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
    (he : a+b+c+d=s) (i j : Fin 3) :
    0 ≤ (base h v a i + ray h v t b i) + (base h v c j + ray h v t d j) := by
  obtain ⟨k,hki,hkj⟩ := disjoint i j
  obtain ⟨x,hx,h₁,hb₁⟩ := hv.unpack h a b hki
  obtain ⟨y,hy,h₂,hb₂⟩ := hv.unpack h c d hkj
  have x1 := mk_slice (hv.vert k) hv.tip hy (hv.vert j) (s:=s) (by rw [← h₂]; abel)
  have x2 := mk_slice hx (hv.vert i) (hv.vert k) hv.tip (s:=s) (by rw [← h₁]; abel)
  have hh := tau_test hv.pent ht x1 x2 (mk_slice ha hb hc hd he)
  rw [Fin.sum_univ_four] at hh
  change 0 ≤ tau h (v k) x a+tau h t (v i) b+tau h y (v k) c+tau h (v j) t d at hh
  rw [tau_flip h (v i) t,tau_flip h (v k) y,add_assoc (_+_) _ _] at hh
  rw [hb₁,hb₂]
  exact hh
variable {P : Set E} {a b c d : E}
lemma tau_area (hp : IsPentagon P) (f : C(E,ℝ)) (ha : a ∈ P) (hb : b ∈ P)
    (hc : c ∈ P) : det a b c * tau f a b c = circulation (edgeInt P f) a b c := by
  have ht := row_area hp f hc ha hb
  have hu := row_area hp f hc hb ha
  have hf := (edgeInt_law hp.1 f).1
  rw [show det c a b = det a b c by unfold det; ring] at ht
  rw [show det c b a = -det a b c by unfold det; ring] at hu
  unfold tau
  unfold circulation at ht hu ⊢
  linarith only [ht,hu,hf a b,hf b c,hf c a]

lemma fan_triangle (hp : IsPentagon P) (f : C(E,ℝ)) (ha : a ∈ P) (hb : b ∈ P)
    (hc : c ∈ P) (hd : d ∈ P) :
    det a b d * tau f a b d + det b c d * tau f b c d - det a c d * tau f a c d =
      det a b c * tau f a b c := by
  rw [tau_area hp f ha hb hd,tau_area hp f hb hc hd,tau_area hp f ha hc hd,
    tau_area hp f ha hb hc]
  unfold circulation
  have hf := (edgeInt_law hp.1 f).1
  linarith only [hf b d,hf c a,hf d a,hf d c]
end PentMix.Table.Twin
