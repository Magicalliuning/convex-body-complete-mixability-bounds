import GridReduction

/- Four children of equal area. We use the circulation identity so no
convention about the allocation of boundary points is required. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Mesh

structure Tile where
  a : E
  b : E
  c : E

def half (a b : E) := (1/2:ℝ) • a + (1/2:ℝ) • b

def Tile.subs (t : Tile) (i : Fin 4) : Tile :=
  let u := half t.b t.c
  let v := half t.c t.a
  let w := half t.a t.b
  ![⟨t.a,w,v⟩,⟨w,t.b,u⟩,⟨v,u,t.c⟩,⟨u,v,w⟩] i

def Tile.area (t : Tile) := det t.a t.b t.c
def Tile.value (t : Tile) (f : C(E,ℝ)) := tri f t.a t.b t.c
def Tile.inside (t : Tile) (P : Set E) := t.a ∈ P ∧ t.b ∈ P ∧ t.c ∈ P
def Tile.radius (t : Tile) (r : ℝ) :=
  dist t.a t.b ≤ r ∧ dist t.b t.c ≤ r ∧ dist t.c t.a ≤ r

variable {P : Set E} {a b c : E} {t : Tile} {r : ℝ}

lemma half_mem (a b : E) : half a b ∈ segment ℝ a b :=
  ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩

lemma Tile.inside.down (h : t.inside P) (hp : Convex ℝ P) (i : Fin 4) :
    (t.subs i).inside P := by
  obtain ⟨ha,hb,hc⟩ := h
  have u := hp.segment_subset hb hc (half_mem _ _)
  have v := hp.segment_subset hc ha (half_mem _ _)
  have w := hp.segment_subset ha hb (half_mem _ _)
  fin_cases i
  · exact ⟨ha,w,v⟩
  · exact ⟨w,hb,u⟩
  · exact ⟨v,u,hc⟩
  · exact ⟨u,v,w⟩

lemma sub_area (t : Tile) (i : Fin 4) : (t.subs i).area = t.area/4 := by
  fin_cases i
  · change det t.a (half t.a t.b) (half t.c t.a) = _
    simp only [Tile.area,det,half,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
  · change det (half t.a t.b) t.b (half t.b t.c) = _
    simp only [Tile.area,det,half,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
  · change det (half t.c t.a) (half t.b t.c) t.c = _
    simp only [Tile.area,det,half,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
  · change det (half t.b t.c) (half t.c t.a) (half t.a t.b) = _
    simp only [Tile.area,det,half,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring

lemma sub_sum (hp : IsPentagon P) (h : t.inside P) (ht : 0 < t.area) (f : C(E,ℝ)) :
    (∑ i, (t.subs i).value f) = 4*t.value f := by
  have ha (w : Tile) (hh : w.inside P) :
      w.area * (2*w.value f) = circulation (edgeInt P f) w.a w.b w.c :=
    row_area hp f hh.1 hh.2.1 hh.2.2
  have he (i : Fin 4) := ha (t.subs i) (h.down hp.2.1 i)
  simp only [sub_area] at he
  have hb := ha t h
  let F := edgeInt P f
  let u := half t.b t.c
  let v := half t.c t.a
  let w := half t.a t.b
  have hf := edgeInt_law hp.1 f
  have h₀ : t.area/4 * (2*(t.subs 0).value f) = circulation F t.a w v := he 0
  have h₁ : t.area/4 * (2*(t.subs 1).value f) = circulation F w t.b u := he 1
  have h₂ : t.area/4 * (2*(t.subs 2).value f) = circulation F v u t.c := he 2
  have h₃ : t.area/4 * (2*(t.subs 3).value f) = circulation F u v w := he 3
  have h₄ : F t.a t.b = F t.a w + F w t.b := hf.2 _ _ _ (half_mem _ _)
  have h₅ : F t.b t.c = F t.b u + F u t.c := hf.2 _ _ _ (half_mem _ _)
  have h₆ : F t.c t.a = F t.c v + F v t.a := hf.2 _ _ _ (half_mem _ _)
  have rev : ∀ i j, F j i = -F i j := hf.1
  change t.area * (2*t.value f) = circulation F t.a t.b t.c at hb
  apply mul_left_cancel₀ ht.ne'
  rw [Fin.sum_univ_four]
  unfold circulation at h₀ h₁ h₂ h₃ hb
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆,hb,rev u v,rev v w,rev w u]

end PentMix.Table.Mesh
