import TriSubdivision
import StationaryEdges

/-! Finite linear constraints on simplex averages. No triangle is omitted
just because its signed area is zero. All coefficients use only arithmetic
on the coordinates. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Vary

variable {p : Corners} {F : C(E,ℝ)} {a b c z : E} {n : ℕ}

lemma split_coord (F : C(E,ℝ)) (h : det b c z = 0) (a : E) (j : Fin 2) :
    (c j-b j)*tri F a b c = (z j-b j)*tri F a b z + (c j-z j)*tri F a z c := by
  by_cases he : b=c
  · subst c
    rw [reverse_all F a z b]
    ring
  obtain ⟨t,rfl⟩ := flat_parameter he h
  have ht : ((1-t) • b + t • c) j = (1-t)*b j + t*c j := by
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  rw [ht]
  have hf := divide_side F a b c t
  linear_combination (c j-b j)*hf

lemma four_points (F : C(E,ℝ)) (a b c z : E) :
    piece F a b c = piece F z a b + piece F z b c + piece F z c a := by
  simp only [decomposition]
  linarith only [line_rev F z a,line_rev F z b,line_rev F z c]

variable {ι : Type} {r : ι → E}

def record (F : C(E,ℝ)) (r : ι → E) (i j k : ι) := tri F (r i) (r j) (r k)
def weighted (r : ι → E) (T : ι → ι → ι → ℝ) (i j k : ι) :=
  det (r i) (r j) (r k) * T i j k

def word (n : ℕ) (r : ι → E) (a : Fin n → ι) := ∑ j, r (a j) = 0

structure NegativeValues (n : ℕ) (r : ι → E) (e : Fin 5 → ι) (T : ι → ι → ι → ℝ) : Prop where
  equal : ∀ i j, r i = r j → ∀ a b, T i a b = T j a b
  cycle : ∀ i j k, T j k i = T i j k
  swap : ∀ i j k, T i k j = T i j k
  fan : ∀ i j k z, weighted r T i j k = weighted r T z i j +
    weighted r T z j k + weighted r T z k i
  divide : ∀ i j k z, det (r j) (r k) (r z) = 0 → ∀ t : Fin 2,
    (r k t-r j t)*T i j k = (r z t-r j t)*T i j z + (r k t-r z t)*T i z k
  edge : ∀ i, T (e i) (e i) (e (Rim.turn i)) = 0 ∧
    T (e i) (e (Rim.turn i)) (e (Rim.turn i)) = 0
  negative : weighted r T (e 0) (e 1) (e 2) + weighted r T (e 0) (e 2) (e 3) +
    weighted r T (e 0) (e 3) (e 4) < 0
  rows : ∀ A B C : Fin n → ι, word n r A → word n r B → word n r C →
    0 ≤ ∑ i, T (A i) (B i) (C i)

lemma Global.simplex (hf : Global n F) {A B C : Fin n → ι}
    (ha : word n r A) (hb : word n r B) (hc : word n r C) :
    0 ≤ ∑ i, record F r (A i) (B i) (C i) := by
  have hi (i : Fin n) : Integrable (fun u => F (pt (r (A i)) (r (B i)) (r (C i)) u))
      (volume.restrict S) :=
    (F.continuous.comp (cont_pt _ _ _)).continuousOn.integrableOn_compact compact_S
  unfold record tri
  rw [← integral_finsetSum _ (f:=fun i u => F (pt (r (A i)) (r (B i)) (r (C i)) u))
    (fun i _ => hi i)]
  apply integral_nonneg
  intro u
  apply hf
  unfold word at ha hb hc
  simp only [pt,Finset.sum_add_distrib,← Finset.smul_sum,ha,hb,hc,smul_zero,add_zero]

lemma force_values (hf : Global n F) (hn : score F p < 0) (he : AllEdges F p)
    (r : ι → E) (e : Fin 5 → ι) (hv : ∀ j, r (e j) = p j) :
    NegativeValues n r e (record F r) := by
  refine ⟨?_,fun i j k => (cycle_all F _ _ _).1,fun i j k => reverse_all F _ _ _,
    fun i j k z => four_points F _ _ _ _,fun i j k z hd t => split_coord F hd _ t,?_,?_,?_⟩
  · intro i j h a b
    unfold record
    rw [h]
  · intro i
    simp only [record,hv]
    fin_cases i
    · exact he.1
    · exact he.2.1
    · exact he.2.2.1
    · exact he.2.2.2.1
    · exact he.2.2.2.2
  · simp only [weighted,record,hv]
    exact hn
  exact fun _ _ _ ha hb hc => hf.simplex ha hb hc

def Reject (n : ℕ) (p : Corners) : Prop :=
  ∃ (N : ℕ) (r : Fin N → E) (e : Fin 5 → Fin N), (∀ i, r (e i) = p i) ∧
    ∀ T, ¬ NegativeValues n r e T

end PentMix.Table.Vary
