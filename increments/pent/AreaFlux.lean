import GlobalMinimum

/-! A global triangle identity and an exact first-order expansion.
The first two lemmas extend the edge-integral argument in PentagonEdges
and PentagonFlat to arbitrary compact convex supports. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Vary

variable {P : Set E}

private theorem edgeRatio (hk : IsCompact P) (hv : Convex ℝ P) (f : C(E, ℝ)) {a b c : E}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : det a b c ≠ 0) :
    ratio (edgeInt P f) a b c = 2 * tri f a b c := by
  have hi := integrable_edge hk f
  have hsub : cell a b c ⊆ P := by
    rintro _ ⟨u,hu,rfl⟩
    exact pt_mem hv ha hb hc hu
  have h : sign (det a b c) * (edgeInt P f b c + edgeInt P f c a + edgeInt P f a b) =
      2 * |det a b c| * tri f a b c := by
    have hi' : Integrable (fun x => f x * edge x b c + f x * edge x c a) (volume.restrict P) :=
      (hi b c).add (hi c a)
    unfold edgeInt
    rw [← integral_add (hi b c) (hi c a), ← integral_add hi' (hi a b),
      ← integral_const_mul, mul_assoc, ← integral_cell, ← integral_const_mul,
      ← Measure.restrict_restrict_of_subset hsub, ← integral_indicator (cell_compact a b c).measurableSet]
    apply setIntegral_congr_ae hk.measurableSet
    filter_upwards [loop_cell hd] with x hx
    intro _
    have hl := congrArg (fun r : ℝ => f x * r) hx
    simp only [loop] at hl
    by_cases h : x ∈ cell a b c
    · rw [indicator_of_mem h] at hl ⊢
      linarith only [hl]
    · rw [indicator_of_notMem h] at hl ⊢
      linarith only [hl]
  apply (div_eq_iff hd).mpr
  rcases lt_or_gt_of_ne hd with h'|h'
  · rw [abs_of_neg h',show sign (det a b c) = -1 by simp [sign,h',h'.not_gt]] at h
    linarith only [h]
  · rw [abs_of_pos h',show sign (det a b c) = 1 by simp [sign,h']] at h
    linarith only [h]

private theorem row {a b c : E} (hk : IsCompact P) (hv : Convex ℝ P) (f : C(E,ℝ))
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) :
    det a b c * (2 * tri f a b c) = circulation (edgeInt P f) a b c := by
  by_cases hd : det a b c = 0
  · rw [hd,zero_mul,circulation]
    linarith only [(edgeInt_law hk f).flat hd]
  · have he := edgeRatio hk hv f ha hb hc hd
    unfold ratio at he
    unfold circulation
    linarith only [(div_eq_iff hd).mp he]

def line (F : C(E,ℝ)) (a b : E) := piece F 0 a b

lemma decomposition (F : C(E,ℝ)) (a b c : E) :
    piece F a b c = line F a b + line F b c + line F c a := by
  let K := convexHull ℝ ({0,a,b,c} : Set E)
  have hk : IsCompact K := (show ({0,a,b,c} : Set E).Finite by simp).isCompact_convexHull ℝ
  have h : Convex ℝ K := convex_convexHull _ _
  have h₀ : (0:E) ∈ K := subset_convexHull ℝ _ (by simp)
  have ha : a ∈ K := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ K := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ K := subset_convexHull ℝ _ (by simp)
  have h₁ := row hk h F ha hb hc
  have h₂ := row hk h F h₀ ha hb
  have h₃ := row hk h F h₀ hb hc
  have h₄ := row hk h F h₀ hc ha
  unfold circulation at h₁ h₂ h₃ h₄
  unfold line piece
  linarith only [h₁,h₂,h₃,h₄,(edgeInt_law hk F).1 0 a,
    (edgeInt_law hk F).1 0 b,(edgeInt_law hk F).1 0 c]

lemma line_rev (F : C(E,ℝ)) (a b : E) : line F b a = -line F a b := by
  have ha : line F a a = 0 := by simp [line,piece,det]
  have hb : piece F a b a = 0 := by simp [piece,det]
  linarith only [ha,hb,decomposition F a b a]

lemma score_lines (F : C(E,ℝ)) (p : Corners) :
    score F p = boundary (line F) (p 0) (p 1) (p 2) (p 3) (p 4) := by
  simp only [score,decomposition,boundary]
  linarith only [line_rev F (p 0) (p 2),line_rev F (p 0) (p 3)]

def move (p v : Corners) (t : ℝ) : Corners := fun i => p i + t • v i

def changeEdge (F : C(E,ℝ)) (x y v w : E) (t : ℝ) : ℝ :=
  det 0 v (y+t • w-x) * tri F x (x+t • v) (y+t • w) +
  det 0 w (y-x) * tri F x (y+t • w) y

lemma edge_difference (F : C(E,ℝ)) (x y v w : E) (t : ℝ) :
    line F (x+t • v) (y+t • w) - line F x y =
      t * changeEdge F x y v w t + line F (x+t • v) x + line F y (y+t • w) := by
  have h₁ : det x (x+t • v) (y+t • w) = t*det 0 v (y+t • w-x) := by
    simp only [det,PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,PiLp.sub_apply,smul_eq_mul]
    ring
  have h₂ : det x (y+t • w) y = t*det 0 w (y-x) := by
    simp only [det,PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,PiLp.sub_apply,smul_eq_mul]
    ring
  have he : t * changeEdge F x y v w t =
      piece F x (x+t • v) (y+t • w) + piece F x (y+t • w) y := by
    rw [changeEdge,piece,piece,h₁,h₂]
    ring
  rw [he,decomposition,decomposition]
  linarith only [line_rev F x (y+t • w),line_rev F x (x+t • v),
    line_rev F y (y+t • w),line_rev F x y]

def flux (F : C(E,ℝ)) (p v : Corners) (t : ℝ) : ℝ :=
  changeEdge F (p 0) (p 1) (v 0) (v 1) t + changeEdge F (p 1) (p 2) (v 1) (v 2) t +
  changeEdge F (p 2) (p 3) (v 2) (v 3) t + changeEdge F (p 3) (p 4) (v 3) (v 4) t +
  changeEdge F (p 4) (p 0) (v 4) (v 0) t

theorem score_move (F : C(E,ℝ)) (p v : Corners) (t : ℝ) :
    score F (move p v t) = score F p + t * flux F p v t := by
  rw [score_lines,score_lines]
  have he (i j : Fin 5) := edge_difference F (p i) (p j) (v i) (v j) t
  have hr (i : Fin 5) := line_rev F (p i) (p i+t • v i)
  unfold move boundary flux
  linarith only [he 0 1,he 1 2,he 2 3,he 3 4,he 4 0,hr 0,hr 1,hr 2,hr 3,hr 4]

lemma flux_cont (F : C(E,ℝ)) (p : Corners) :
    Continuous (fun v : Corners × ℝ => flux F p v.1 v.2) := by
  have h (i j : Fin 5) : Continuous (fun v : Corners × ℝ =>
      changeEdge F (p i) (p j) (v.1 i) (v.1 j) v.2) := by
    unfold changeEdge
    apply Continuous.add <;> apply Continuous.mul
    · unfold det
      fun_prop
    · apply cont_tri <;> fun_prop
    · unfold det
      fun_prop
    · apply cont_tri <;> fun_prop
  exact ((((h 0 1).add (h 1 2)).add (h 2 3)).add (h 3 4)).add (h 4 0)

end PentMix.Table.Vary
