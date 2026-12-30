import CornerBoundary

/-! Chart variables are positive. The model checks the three common
denominators by polynomial signs and the centroid by two polynomial
identities. Degenerate row triangles are allowed. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Corner
open Skew SkewOut Normalize Vary Vary.Block SkewFiveFast Bi Birkhoff

structure Chart where
  r : Poly
  u : Poly
  v : Poly
  f : Poly
  g : Poly

def Chart.shape (C : Chart) (x y : ℝ) : Shape :=
  ⟨val x y C.r, val x y C.u, val x y C.v, val x y C.f, val x y C.g⟩

def Chart.area (C : Chart) :=
  subP (plus (plus (times C.r C.r) (times C.u C.r)) (times C.v C.r)) (times C.u C.v)

def numer (r u v : Poly) :=
  plus (times u (times r r)) (times (times v v) (subP r u))

structure Sound (C : Chart) : Prop where
  up : Bi.pp C.u = true
  vp : Bi.pp C.v = true
  ur : Bi.pp (subP C.r C.u) = true
  vr : Bi.pp (subP C.r C.v) = true
  fx : Bi.eq (times C.area C.f) (numer C.r C.u C.v) = true
  gy : Bi.eq (times C.area C.g) (numer C.r C.v C.u) = true

theorem Sound.ready {C : Chart} (h : Sound C) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Ready (C.shape x y) := by
  have hr := Bi.pos _ h.ur hx hy
  have ht := Bi.pos _ h.vr hx hy
  rw [val_subP] at hr ht
  refine ⟨⟨Bi.pos _ h.up hx hy,Bi.pos _ h.vp hx hy,sub_pos.mp hr,sub_pos.mp ht⟩,?_,?_⟩
  · have hh := Bi.verified _ _ h.fx x y
    simpa only [Chart.area,numer,Chart.shape,Shape.area,val_subP,plus_apply,times_apply,pow_two]
      using hh
  · have hh := Bi.verified _ _ h.gy x y
    simpa only [Chart.area,numer,Chart.shape,Shape.area,val_subP,plus_apply,times_apply,pow_two]
      using hh

def xPoly (C : Chart) : Fin 10 → Poly :=
  ![[],C.r,C.r,C.v,[],C.f,[],C.f,C.f,subP C.f C.v]
def yPoly (C : Chart) : Fin 10 → Poly :=
  ![[],[],C.u,C.r,C.r,[],subP (plus C.r C.g) C.u,subP (plus C.r C.g) C.u,C.g,C.g]

lemma x_nodes (C : Chart) (x y : ℝ) (j : Fin 10) :
    val x y (xPoly C j) = nodes (C.shape x y) j 0 := by
  fin_cases j <;> simp [xPoly,nodes,Chart.shape,O,B,Param.C,D,E₀,xy,val_subP,val]

lemma y_nodes (C : Chart) (x y : ℝ) (j : Fin 10) :
    val x y (yPoly C j) = nodes (C.shape x y) j 1 := by
  fin_cases j <;> simp [yPoly,nodes,Chart.shape,O,B,Param.C,D,E₀,xy,val_subP,plus_apply,val]

def detP (C : Chart) (t : Face 10) :=
  subP (times (subP (xPoly C t.2.1) (xPoly C t.1)) (subP (yPoly C t.2.2) (yPoly C t.1)))
       (times (subP (xPoly C t.2.2) (xPoly C t.1)) (subP (yPoly C t.2.1) (yPoly C t.1)))

lemma det_eval (C : Chart) (x y : ℝ) (t : Face 10) :
    val x y (detP C t) = oriented (nodes (C.shape x y)) t := by
  simp only [detP,oriented,det,val_subP,times_apply,x_nodes,y_nodes]

end PentMix.Table.Param.Corner
