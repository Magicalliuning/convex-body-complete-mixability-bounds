import PentagonLevelEdge
import Further

/- Four sides of a quadrilateral can be paid for in opposite pairs.
Every condition is an equality or inequality on the input geometry. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Level
variable {P : Set E} {a b c d e x y z w g : E} {α β γ W t H : ℝ}
variable {h : C(E,ℝ)} {l : Plane}

def Alone (a b c d x : E) (r u : ℝ) :=
  (r = 0 ∧ u = 0) ∨ (0 ≤ u ∧ ∃ t, OptionAt a b c d x t ∧ r=u*t)

def Opposite (a b c d x y : E) (W : ℝ) :=
  ∃ m u v : ℝ, 0 ≤ m ∧ (m=0 ∨ Reach a b c d (x+y)) ∧
    Alone a b c d x (-det a b x-m) u ∧ Alone c d a b y (-det c d y-m) v ∧
    m+u+v=W

lemma Fits.alone (f : Fits P g a b c d h l H) (hx : x ∈ P)
    (ha : Alone a b c d x α β) : α * loss h l H a b x ≤ β * H := by
  rcases ha with ⟨rfl,rfl⟩|⟨hv,t,ht,rfl⟩
  · simp
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (f.bound hx ht) hv

lemma Fits.opposite (f : Fits P g a b c d h l H) (hx : x ∈ P) (hy : y ∈ P)
    (hp : Opposite a b c d x y W) :
    (-det a b x)*loss h l H a b x + (-det c d y)*loss h l H c d y ≤ W*H := by
  obtain ⟨m,u,v,hm,hr,hu,hv,rfl⟩ := hp
  have he : m*(loss h l H a b x+loss h l H c d y) ≤ m*H := by
    rcases hr with rfl|hr
    · simp
    exact mul_le_mul_of_nonneg_left (f.paired hx hy hr) hm
  linarith only [he,f.alone hx hu,f.turn.turn.alone hy hv]

lemma rim_decomposition {F : E → E → ℝ} (hf : PathLaw F)
    (hx : x ∈ segment ℝ a b) (hy : y ∈ segment ℝ b c) (hz : z ∈ segment ℝ c d) :
    boundary F a b c d e =
      circulation F e x y + circulation F e y z -
      circulation F e x a - circulation F x y b -
      circulation F y z c - circulation F z e d := by
  unfold boundary circulation
  linarith only [hf.2 a b x hx,hf.2 b c y hy,hf.2 c d z hz,
    hf.1 a x,hf.1 x b,hf.1 b y,hf.1 y c,hf.1 c z,hf.1 z d,hf.1 d e,hf.1 e a,hf.1 e y]

structure Cuts (P : Set E) (a b c d e x y z : E) (U V : ℝ) : Prop where
  board : Board P (4 • centroid P) e x y z
  edge1 : x ∈ segment ℝ a b
  edge2 : y ∈ segment ℝ b c
  edge3 : z ∈ segment ℝ c d
  even : Opposite e x y z a c U
  odd : Opposite x y z e b d V
  total : 4*(U+V) ≤ twice a b c d e

theorem Cuts.four (hc : Cycle P a b c d e) (k : Cuts P a b c d e x y z α β) :
    Mix P 4 := by
  have hp := k.board.pent
  apply Dual.joint_of_test hp
  intro f hf
  obtain ⟨l,H,s⟩ := k.board.calibrate hf
  apply s.integrate hc
  rw [rim_decomposition (wall_law hp f l H) k.edge1 k.edge2 k.edge3,
    wall_circ hp s.va s.vb s.vc,wall_circ hp s.va s.vc s.vd,
    wall_circ hp s.va s.vb hc.mem,wall_circ hp s.vb s.vc hc.next.mem,
    wall_circ hp s.vc s.vd hc.next.next.mem,wall_circ hp s.vd s.va hc.next.next.next.mem,
    s.zero₃,s.zero₁]
  linarith only [s.opposite hc.mem hc.next.next.mem k.even,
    s.turn.opposite hc.next.mem hc.next.next.next.mem k.odd,
    mul_le_mul_of_nonneg_right k.total s.nonneg]

def HasCuts (P : Set E) :=
  ∃ a b c d e x y z U V, Cycle P a b c d e ∧ Cuts P a b c d e x y z U V

theorem HasCuts.published (ht : HasCuts P) : Published P 4 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hc,k⟩ := ht
  exact (published_iff k.board.pent 4).mpr (k.four hc)

theorem reduced :
    AllPentagons ↔ ∀ P, IsPentagon P → Mix P 3 ∧
      (¬ HasCuts P → Mix P 4) ∧ (UncoveredFive P → Mix P 5) := by
  rw [further]
  constructor
  · intro h P hp
    exact ⟨(h P hp).1,fun _ => (h P hp).2.1,(h P hp).2.2⟩
  intro h P hp
  refine ⟨(h P hp).1,?_,(h P hp).2.2⟩
  by_cases h₄ : HasCuts P
  · exact (published_iff hp 4).mp h₄.published
  exact (h P hp).2.1 h₄

end PentMix.Table.Level
