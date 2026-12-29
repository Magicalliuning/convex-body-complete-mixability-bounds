import Mesh

noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Mesh
variable {P : Set E} {a b c : E} {t : Tile} {r : ℝ} {m : ℕ}

lemma left_dist (a b : E) : dist a (half a b) = dist a b / 2 := by
  rw [dist_eq_norm,dist_eq_norm,show a-half a b = (1/2:ℝ) • (a-b) by
    ext i; simp only [half,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]; ring,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  ring

lemma right_dist (a b : E) : dist (half a b) b = dist a b / 2 := by
  rw [show half a b = half b a from add_comm _ _,dist_comm,left_dist,dist_comm b a]

lemma across_dist (a b c : E) : dist (half a b) (half b c) = dist c a / 2 := by
  rw [dist_comm c a,dist_eq_norm,dist_eq_norm,
    show half a b-half b c = (1/2:ℝ) • (a-c) by
      ext i; simp only [half,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul];ring,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  ring

lemma Tile.radius.down (h : t.radius r) (i : Fin 4) : (t.subs i).radius (r/2) := by
  obtain ⟨ha,hb,hc⟩ := h
  have u := div_le_div_of_nonneg_right ha (by norm_num : (0:ℝ)≤2)
  have v := div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ)≤2)
  have w := div_le_div_of_nonneg_right hc (by norm_num : (0:ℝ)≤2)
  have L (a b : E) (h : dist a b/2 ≤ r/2) : dist a (half a b) ≤ r/2 := by rwa [left_dist]
  have R (a b : E) (h : dist a b/2 ≤ r/2) : dist (half a b) b ≤ r/2 := by rwa [right_dist]
  have T (a b c : E) (h : dist c a/2 ≤ r/2) : dist (half a b) (half b c) ≤ r/2 := by rwa [across_dist]
  have X := T t.a t.b t.c w
  have Y := T t.b t.c t.a u
  have Z := T t.c t.a t.b v
  fin_cases i
  · exact ⟨L _ _ u,by rw [dist_comm];exact Z,R _ _ w⟩
  · exact ⟨R _ _ u,L _ _ v,by rw [dist_comm];exact X⟩
  · exact ⟨by rw [dist_comm];exact Y,R _ _ v,L _ _ w⟩
  · exact ⟨Y,Z,X⟩

lemma Tile.radius.mem_ball (h : t.radius r) {p : E} (hp : p ∈ S) :
    dist (pt t.a t.b t.c p) t.a ≤ r := by
  have ha := h.1
  have hc := h.2.2
  have hr : 0 ≤ r := dist_nonneg.trans ha
  have hb := hp.1
  have hd := hp.2.1
  rw [dist_eq_norm,show pt t.a t.b t.c p - t.a =
    (p 0) • (t.b-t.a) + (p 1) • (t.c-t.a) by
      ext i; simp only [pt,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul];ring]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hb,abs_of_nonneg hd,
    ← dist_eq_norm,← dist_eq_norm,dist_comm t.b t.a]
  linarith only [mul_le_mul_of_nonneg_left ha hb,mul_le_mul_of_nonneg_left hc hd,
    mul_le_mul_of_nonneg_right hp.2.2 hr]

def depth : ℕ → Type
  | 0 => Unit
  | m+1 => Fin 4 × depth m

instance finiteDepth (m : ℕ) : Fintype (depth m) := by
  induction m with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ m ih =>
    let _ := ih
    exact inferInstanceAs (Fintype (Fin 4 × depth m))

def tileAt (t : Tile) : (m : ℕ) → depth m → Tile
  | 0, _ => t
  | m+1, i => tileAt (t.subs i.1) m i.2

lemma descendants (h : t.inside P) (hp : Convex ℝ P) (hr : t.radius r) (i : depth m) :
    (tileAt t m i).inside P ∧ (tileAt t m i).radius (r/2^m) := by
  induction m generalizing t r with
  | zero => simpa [tileAt] using And.intro h hr
  | succ m ih =>
    rw [tileAt,pow_succ',div_mul_eq_div_div]
    exact ih (h.down hp i.1) (hr.down i.1) i.2

end PentMix.Table.Mesh
