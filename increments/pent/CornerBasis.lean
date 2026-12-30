import OrbitVerify
import SkewOutChart

/-! Four balanced columns on the residual corner of the beveled square.
The same construction works on any rational chart with a common scale. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Corner
open Skew SkewOut Normalize Vary Vary.Block SkewFiveFast

structure Shape where
  r : ℝ
  u : ℝ
  v : ℝ
  f : ℝ
  g : ℝ

def Shape.size (s : Shape) := Size s.r s.u s.v

def Shape.area (s : Shape) := s.r*s.r+s.u*s.r+s.v*s.r-s.u*s.v

structure Ready (s : Shape) : Prop where
  size : Size s.r s.u s.v
  fx : s.area*s.f = s.u*s.r^2+s.v^2*(s.r-s.u)
  gy : s.area*s.g = s.v*s.r^2+s.u^2*(s.r-s.v)

def corners (s : Shape) : Corners := ![O,B s.r,C s.r s.u,D s.r s.v,E₀ s.r]

def nodes (s : Shape) : Fin 10 → E :=
  ![O,B s.r,C s.r s.u,D s.r s.v,E₀ s.r,xy s.f 0,xy 0 (s.r+s.g-s.u),
    xy s.f (s.r+s.g-s.u),xy s.f s.g,xy (s.f-s.v) s.g]

def vertexId : Fin 5 → Fin 10 := ![0,1,2,3,4]
def sumPt (s : Shape) := xy (s.r+s.f) (s.r+s.g)

variable {s : Shape}

lemma Ready.cycle (h : Ready s) : Rim.ordered (beveled s.r s.u s.v) (corners s) :=
  h.size.order.cycle

lemma vertex_eq (s : Shape) (j : Fin 5) : nodes s (vertexId j) = corners s j := by
  fin_cases j <;> rfl

lemma Ready.mean (h : Ready s) : (3:ℕ) • Rim.mean (corners s) = sumPt s := by
  rw [Rim.mean_eq h.size.pent h.cycle]
  have hc : Cycle (beveled s.r s.u s.v) O (B s.r) (C s.r s.u) (D s.r s.v) (E₀ s.r) :=
    h.size.order.cycle
  ext i
  have he := hc.mean h.size.pent i
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  simp only [PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  apply mul_left_cancel₀ hc.twice_pos.ne'
  have hx := h.fx
  have hy := h.gy
  unfold Shape.area at hx hy
  rw [he]
  fin_cases i <;> simp [sumPt,twice,O,B,C,D,E₀,det,xy]
  · linear_combination -hx
  · linear_combination -hy

def prototype : Fin 4 → Face 10 := ![(0,2,7),(1,4,8),(1,3,9),(2,5,6)]

lemma prototype_sum (s : Shape) (j : Fin 4) :
    nodes s (prototype j).1 + nodes s (prototype j).2.1 + nodes s (prototype j).2.2 = sumPt s := by
  ext i
  fin_cases j <;> fin_cases i <;>
    simp [nodes,prototype,sumPt,O,B,C,D,E₀,xy,PiLp.add_apply]

def goodColumn (a : Fin 3 → Fin 10) :=
  (List.ofFn (fun j : Fin 4 => isPerm3 (prototype j) (a 0,a 1,a 2))).any id

lemma add_permute {N : ℕ} (f : Fin N → E) {a b c x y z : Fin N}
    (hp : isPerm3 (a,b,c) (x,y,z) = true) :
    f x + f y + f z = f a + f b + f c := by
  simp only [isPerm3,applyPerm3,Bool.or_eq_true,decide_eq_true_eq,Prod.mk.injEq] at hp
  rcases hp with (((((⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)|⟨rfl,rfl,rfl⟩)|⟨rfl,rfl,rfl⟩)|⟨rfl,rfl,rfl⟩)|⟨rfl,rfl,rfl⟩) <;> abel

theorem column_sum (h : Ready s) {a : Fin 3 → Fin 10} (ha : goodColumn a = true) :
    ∑ i, nodes s (a i) = (3:ℕ) • Rim.mean (corners s) := by
  obtain ⟨_,hx,hx'⟩ := List.any_eq_true.mp ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  rw [Fin.sum_univ_three,h.mean,← prototype_sum s j]
  exact add_permute (nodes s) (a:=(prototype j).1) (b:=(prototype j).2.1)
    (c:=(prototype j).2.2) hx'

end PentMix.Table.Param.Corner
