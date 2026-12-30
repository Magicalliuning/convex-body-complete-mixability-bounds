import CornerChart

/-! Nonnegative combinations of balanced three-copy arrays. The finite
checks are separated from any particular choice of chart and coefficients.
The use of a coefficient checker separate from the geometric cover is
inspired by jleguina's A315907 proof in Open Math Agents. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Corner
open Skew SkewOut Normalize Vary Vary.Block SkewFiveFast Bi Birkhoff

variable {m k : ℕ}

structure Packet (m k : ℕ) where
  T : Fin k → Face 10
  A : Fin m → Fin 3 → Fin 10
  B : Fin m → Fin 3 → Fin 10
  C : Fin m → Fin 3 → Fin 10
  slot : Fin m → Fin 3 → Fin k
  w : Fin m → Poly
  charge : Fin k → Poly
  goal : Poly
  witness : Fin m

def Packet.key (q : Packet m k) (i : Fin m) (j : Fin 3) : Key k := .inl (q.slot i j)

structure Farkas (C : Chart) (q : Packet m k) : Prop where
  valid : Sound C
  positive : Bi.pp (q.w q.witness) = true
  nonnegative : ∀ i, Bi.nn (q.w i) = true
  a : ∀ i, goodColumn (q.A i) = true
  b : ∀ i, goodColumn (q.B i) = true
  c : ∀ i, goodColumn (q.C i) = true
  matchRows : ∀ i j,
    isPerm3 (q.T (q.slot i j)) (q.A i j,q.B i j,q.C i j) = true
  regroup : ∀ t, Bi.eq (aggregate q.w q.key (.inl t))
    (times (detP C (q.T t)) (q.charge t)) = true
  scale : Bi.nn q.goal = true
  edges : Balanced q.T q.charge q.goal

lemma no_sides (q : Packet m k) (s : Shape) (w : Fin m → ℝ)
    (i : Fin 5) (j : Bool) :
    total w q.key (.inr (i,j)) = velocityAt (corners s) 0 i j := by
  simp [Block.total,Packet.key,velocityAt,det]

theorem Farkas.result {C : Chart} {q : Packet m k} (h : Farkas C q)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Published (beveled (val x y C.r) (val x y C.u) (val x y C.v)) 3 := by
  let s := C.shape x y
  have hs : Ready s := h.valid.ready hx hy
  refine Block.verified hs.size.pent hs.cycle (nodes s) vertexId (vertex_eq s) q.T
    q.A q.B q.C (fun b => val x y (q.w b)) q.key
    (fun b => Bi.nonneg _ (h.nonnegative b) hx.le hy.le)
    ⟨q.witness,Bi.pos _ h.positive hx hy⟩ (fun b j => h.matchRows b j)
    (fun b => column_sum hs (h.a b)) (fun b => column_sum hs (h.b b))
    (fun b => column_sum hs (h.c b)) (fun t => val x y (q.charge t)) 0
    ?_ (no_sides q s _) (Bi.nonneg _ h.scale hx.le hy.le)
    (boundary_from_balance s q.T q.charge q.goal h.edges x y)
  intro t
  rw [← val_aggregate,Bi.verified _ _ (h.regroup t) x y,times_apply,det_eval]

def shapePoint (C : Chart) (x y : ℝ) :=
  (val x y C.u / val x y C.r, val x y C.v / val x y C.r)

theorem Farkas.unit {C : Chart} {q : Packet m k} (h : Farkas C q)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Published (beveled 1 (shapePoint C x y).1 (shapePoint C x y).2) 3 :=
  scaled_n (h.valid.ready hx hy).size (h.result hx hy)

end PentMix.Table.Param.Corner
