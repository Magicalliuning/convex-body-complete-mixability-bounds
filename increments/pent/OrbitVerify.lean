import OrbitIncidence

/-! Soundness of finite incidence certificates with a linear side correction. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Vary.Block

variable {n m N K : ℕ} {P : Set E} {p : Corners} {a : ℝ}

def oriented (r : Fin N → E) (t : Face N) := det (r t.1) (r t.2.1) (r t.2.2)
def cycleSum (r : Fin N → E) (t : Face N) (G : E → E → ℝ) :=
  circulation G (r t.1) (r t.2.1) (r t.2.2)

def velocityAt (p : Corners) (M : End2) (i : Fin 5) (k : Bool) :=
  det 0 (M (adjusted p (if k then Rim.turn i else i))) (p (Rim.turn i) - p i)

lemma velocity_sum (p : Corners) (F : C(E,ℝ)) (M : End2) :
    ∑ i, rate F (p i) (p (Rim.turn i)) (M (adjusted p i)) (M (adjusted p (Rim.turn i))) =
      speed F p (atList (adjusted p) M) := by
  rw [Fin.sum_univ_five,speed_eq]
  rfl

lemma sum_sides (r : Fin N → E) (e : Fin 5 → Fin N) (he : ∀ i, r (e i) = p i)
    (M : End2) (F : C(E,ℝ)) :
    ∑ x : Fin 5 × Bool, velocityAt p M x.1 x.2 * face r (edgeFace e x.1 x.2) F =
      speed F p (atList (adjusted p) M) := by
  rw [Fintype.sum_prod_type,← velocity_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp [edgeFace,face,he,velocityAt,rate,add_comm]

lemma sum_triangles (r : Fin N → E) (T : Fin K → Face N) (w : Fin K → ℝ)
    (F : C(E,ℝ))
    (h : ∀ G : E → E → ℝ, PathLaw G →
      ∑ k, w k * cycleSum r (T k) G = a * boundary G (p 0) (p 1) (p 2) (p 3) (p 4)) :
    ∑ k, oriented r (T k) * w k * face r (T k) F = a * score F p := by
  rw [score_lines,← h (line F) (line_path F)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (oriented _ _),mul_assoc]
  exact congrArg (w k * ·) (decomposition F _ _ _)

theorem verified [NeZero n] (hp : IsPentagon P) (h : Rim.ordered P p)
    (r : Fin N → E) (e : Fin 5 → Fin N) (he : ∀ i, r (e i) = p i)
    (T : Fin K → Face N) (A B C : Fin m → Fin n → Fin N)
    (w : Fin m → ℝ) (z : Fin m → Fin n → Key K)
    (hw : ∀ b, 0 ≤ w b) (hw' : ∃ b, 0 < w b)
    (hz : ∀ b i, Param.SkewFiveFast.isPerm3 (read T e (z b i)) (A b i,B b i,C b i) = true)
    (ha : ∀ b, ∑ i, r (A b i) = n • Rim.mean p)
    (hb : ∀ b, ∑ i, r (B b i) = n • Rim.mean p)
    (hc : ∀ b, ∑ i, r (C b i) = n • Rim.mean p)
    (v : Fin K → ℝ) (M : End2)
    (ht : ∀ k, total w z (.inl k) = oriented r (T k) * v k)
    (hs : ∀ i j, total w z (.inr (i,j)) = velocityAt p M i j)
    (hn : 0 ≤ a)
    (hedge : ∀ G : E → E → ℝ, PathLaw G →
      ∑ k, v k * cycleSum r (T k) G = a * boundary G (p 0) (p 1) (p 2) (p 3) (p 4)) :
    Published P n := by
  refine tableau hp h (fun b i => r (A b i)) (fun b i => r (B b i)) (fun b i => r (C b i))
    w hw hw' ha hb hc a hn M ?_
  intro F
  rw [row_sum r F e T w z A B C hz,Fintype.sum_sum_type]
  have hu (q : Fin 5 × Bool) : total w z (.inr q) = velocityAt p M q.1 q.2 := hs _ _
  have hv (q : Fin 5 × Bool) : read T e (.inr q) = edgeFace e q.1 q.2 := rfl
  simp only [ht,hu,hv,show ∀ k, read T e (.inl k) = T k from fun _ => rfl]
  rw [sum_triangles r T v F hedge,sum_sides r e he M F]

end PentMix.Table.Vary.Block
