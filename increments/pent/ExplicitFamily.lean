import Estimate3
import Estimate4
import Estimate5
import Coordinates
import FiniteResidual

/- Quantitative neighborhoods and transport to arbitrary affine frames. -/
noncomputable section
namespace PentMix.Table.Local
open Normalize

variable {p : Verts} {P : Set E} {a b c d e o r s : E} {n : ℕ}

theorem Box.every (hp : Box p) (hn : 3 ≤ n) : Mix (region p) n :=
  (mix_all_iff _).mpr ⟨P3.exact_mix hp,P4.exact_mix hp,P5.exact_mix hp⟩ n hn

theorem explicit_box (p : Verts) (ht : ∀ (i : Fin 5) (j : Fin 2),
    |p i j - point i j| ≤ 1/10^10) :
    IsPentagon (region p) ∧ ∀ n : ℕ, 3 ≤ n → Published (region p) n := by
  have h : Tight p := ht
  exact ⟨h.order.isPentagon,fun n hn => (published_iff h.order.isPentagon n).mpr
    (h.box.every hn)⟩

def Check (p : Verts) : Prop :=
  Tight p ∨ ((∀ i, Near (p i) (point i) (1/10^8)) ∧ Near (meanData p) fixedG (1/10^8))

lemma Check.box (h : Check p) : Box p := by
  rcases h with h|⟨h,hg⟩
  · exact h.box
  have hd : positive p := by
    have ho (i j k : Fin 5) (hs : 1 ≤ det (point i) (point j) (point k)) :
        0 < det (p i) (p j) (p k) := by
      have hb := (abs_le.mp (det_error (h i) (h j) (h k)
        (smallPoint i) (smallPoint j) (smallPoint k) (by norm_num))).1
      linarith only [hs,hb]
    refine ⟨ho 0 1 2 ?_,ho 0 1 3 ?_,ho 0 1 4 ?_,ho 0 2 3 ?_,ho 0 2 4 ?_,ho 0 3 4 ?_,
      ho 1 2 3 ?_,ho 1 2 4 ?_,ho 1 3 4 ?_,ho 2 3 4 ?_⟩
    all_goals norm_num [det,base0,base1,base2,base3,base4,Five.Sample.a,Five.Sample.b,
      Five.Sample.c,Five.Sample.d,Five.Sample.x]
  rw [meanData_eq hd] at hg
  exact ⟨h,hg⟩

theorem Check.image (h : Check p) (hr : det 0 r s ≠ 0) (o : E) (hn : 3 ≤ n) :
    Published (frame o r s '' region p) n := by
  obtain ⟨μ,hm,hf,hs⟩ := frame_joint (o:=o) hr (h.box.every hn)
  exact ⟨μ,hm,hf,_,hs⟩

def coords (a c d x : E) :=
  xy (3 * det c x a / det c d a) (2 * det c d x / det c d a)

def chart (a b c d e : E) : Verts :=
  ![xy 0 2, coords a c d b, xy 0 0, xy 3 0, coords a c d e]

def rowX (c d : E) := (1/3:ℝ) • (d-c)
def rowY (a c : E) := (1/2:ℝ) • (a-c)

lemma coeff (ht : det c d a ≠ 0) (x : E) :
    frame c (rowX c d) (rowY a c) (coords a c d x) = x := by
  rw [coords,frame_xy]
  ext j
  simp only [rowX,rowY,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  field_simp
  have hv := det_coords c d a x j
  have hu := congrArg (fun w : ℝ => w * c j) (det_split c d a x)
  rw [det_swap c a x] at hv hu
  rw [det_last_swap c a x]
  linarith only [hu,hv]

lemma chart_image (ht : det c d a ≠ 0) (b e : E) :
    frame c (rowX c d) (rowY a c) '' region (chart a b c d e) = hull5 a b c d e := by
  change frame _ _ _ '' hull5 (xy 0 2) (coords a c d b) (xy 0 0) (xy 3 0) (coords a c d e) = _
  rw [frame_hull5,coeff ht b,coeff ht e]
  have hu : frame c (rowX c d) (rowY a c) (xy 0 2) = a := by
    rw [frame_xy,rowY,zero_smul,add_zero,smul_smul]
    norm_num
  have hv : frame c (rowX c d) (rowY a c) (xy 3 0) = d := by
    rw [frame_xy,rowX,zero_smul,add_zero,smul_smul]
    norm_num
  rw [hu,hv,frame_xy,zero_smul,zero_smul,add_zero,add_zero]

theorem chart_every (ht : det c d a ≠ 0) (h : Check (chart a b c d e)) (hn : 3 ≤ n) :
    Published (hull5 a b c d e) n := by
  have hd : det 0 (rowX c d) (rowY a c) ≠ 0 := by
    rw [show det 0 (rowX c d) (rowY a c) = det c d a / 6 by
      simp only [det,rowX,rowY,PiLp.zero_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
      ring]
    exact div_ne_zero ht (by norm_num)
  rw [← chart_image ht b e]
  exact h.image hd c hn

def Covered (P : Set E) := ∃ a b c d e, hull5 a b c d e = P ∧
  det c d a ≠ 0 ∧ Check (chart a b c d e)

lemma Covered.every (h : Covered P) (hn : 3 ≤ n) : Published P n := by
  obtain ⟨a,b,c,d,e,rfl,ht,hc⟩ := h
  exact chart_every ht hc hn

theorem outside : AllPentagons ↔ ∀ p : Verts, positive p → ¬ Covered (region p) →
    (¬ Pass p 3 → Mix (region p) 3) ∧
    (¬ Pass p 4 → ¬ Level.HasCuts (region p) → Mix (region p) 4) ∧
    (¬ Pass p 5 → UncoveredFive (region p) → Mix (region p) 5) := by
  rw [Level.reduced]
  constructor
  · intro h p hp _
    exact ⟨fun _ => (h _ hp.isPentagon).1,fun _ => (h _ hp.isPentagon).2.1,
      fun _ => (h _ hp.isPentagon).2.2⟩
  intro h P hp
  obtain ⟨a,b,c,d,e,hc⟩ := exists_cycle hp
  let p : Verts := ![a,b,c,d,e]
  have hpos : positive p := ⟨hc.abc,hc.abd,hc.abe,hc.acd,hc.ace,hc.ade,hc.bcd,hc.bce,hc.bde,hc.cde⟩
  have he : region p = P := by
    change convexHull ℝ {a,b,c,d,e} = P
    rw [← hc.vertices,hp.hull]
  rw [← he]
  by_cases ha : Covered (region p)
  · have hm (n : ℕ) (hn : 3 ≤ n) := (published_iff hpos.isPentagon n).mp (ha.every hn)
    exact ⟨hm 3 le_rfl,fun _ => hm 4 (by decide),fun _ => hm 5 (by decide)⟩
  obtain ⟨h3,h4,h5⟩ := h p hpos ha
  refine ⟨?_,fun ho => ?_,fun ho => ?_⟩
  · exact (em _).elim (fun h : Pass p 3 => h.mix hpos) h3
  · exact (em _).elim (fun h : Pass p 4 => h.mix hpos) (fun h => h4 h ho)
  exact (em _).elim (fun h : Pass p 5 => h.mix hpos) (fun h => h5 h ho)

end PentMix.Table.Local
