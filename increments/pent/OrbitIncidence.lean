import OrbitCosts
import SkewFiveFast

/-! Group all equal row triangles before matching determinants. A slot can
also refer to either endpoint-weighted average on any of the five sides. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Vary.Block
open Param.SkewFiveFast Param.Bi Param.Birkhoff

variable {n m N K : ℕ}

abbrev Face (N : ℕ) := Fin N × Fin N × Fin N
abbrev Key (K : ℕ) := Fin K ⊕ (Fin 5 × Bool)

def face (r : Fin N → E) (T : Face N) (F : C(E,ℝ)) := tri F (r T.1) (r T.2.1) (r T.2.2)

lemma same (r : Fin N → E) (F : C(E,ℝ)) {a b c x y z : Fin N}
    (hp : isPerm3 (a,b,c) (x,y,z) = true) :
    tri F (r x) (r y) (r z) = tri F (r a) (r b) (r c) := by
  simp only [isPerm3,applyPerm3,Bool.or_eq_true,decide_eq_true_eq,Prod.mk.injEq] at hp
  rcases hp with (((((⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)|⟨rfl,rfl,rfl⟩)|⟨rfl,rfl,rfl⟩)|⟨rfl,rfl,rfl⟩)|⟨rfl,rfl,rfl⟩)
  · rfl
  · exact (cycle_all F _ _ _).1
  · exact (cycle_all F _ _ _).2
  · exact (reverse_all F _ _ _).trans (cycle_all F _ _ _).1
  · exact reverse_all F _ _ _
  · exact (reverse_all F _ _ _).trans (cycle_all F _ _ _).2

def edgeFace (e : Fin 5 → Fin N) (j : Fin 5) : Bool → Face N
  | false => (e j,e j,e (Rim.turn j))
  | true => (e j,e (Rim.turn j),e (Rim.turn j))

def read (T : Fin K → Face N) (e : Fin 5 → Fin N) : Key K → Face N
  | .inl k => T k
  | .inr (i,f) => edgeFace e i f

def total (w : Fin m → ℝ) (z : Fin m → Fin n → Key K) (k : Key K) :=
  ∑ b, ∑ j, if z b j = k then w b else 0

def aggregate (w : Fin m → Poly) (z : Fin m → Fin n → Key K) (k : Key K) :=
  sumPoly (List.ofFn fun b : Fin m =>
    sumPoly (List.ofFn fun j : Fin n => if z b j = k then w b else []))

lemma val_aggregate (x y : ℝ) (w : Fin m → Poly) (z : Fin m → Fin n → Key K) (k : Key K) :
    val x y (aggregate w z k) = total (fun b => val x y (w b)) z k := by
  unfold aggregate total
  simp_rw [val_sum_ofFn]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [val]

lemma collect (w : Fin m → ℝ) (z : Fin m → Fin n → Key K) (g : Key K → ℝ) :
    ∑ b, w b * ∑ j, g (z b j) = ∑ k, total w z k * g k := by
  simp only [total,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ite_mul]

lemma line_path (F : C(E,ℝ)) : PathLaw (line F) := by
  refine ⟨line_rev F,?_⟩
  rintro a b z ⟨u,v,_,_,he,rfl⟩
  have hd : det a b (u • a + v • b) = 0 := by
    rw [det_combo a b a b u v he]
    simp [det]
  have hh := decomposition F a b (u • a + v • b)
  rw [piece,hd,zero_mul,line_rev F (u • a + v • b) b,line_rev F a (u • a + v • b)] at hh
  linarith only [hh]

lemma row_sum (r : Fin N → E) (F : C(E,ℝ)) (e : Fin 5 → Fin N)
    (T : Fin K → Face N) (w : Fin m → ℝ) (z : Fin m → Fin n → Key K)
    (A B C : Fin m → Fin n → Fin N)
    (hz : ∀ b j, isPerm3 (read T e (z b j)) (A b j,B b j,C b j) = true) :
    ∑ b, w b * (∑ j, tri F (r (A b j)) (r (B b j)) (r (C b j))) =
      ∑ k, total w z k * face r (read T e k) F := by
  rw [← collect w z (fun k => face r (read T e k) F)]
  refine Finset.sum_congr rfl fun b _ => congrArg (w b * ·) ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  exact same r F (a:=(read T e (z b j)).1) (b:=(read T e (z b j)).2.1)
    (c:=(read T e (z b j)).2.2) (hz b j)

end PentMix.Table.Vary.Block
