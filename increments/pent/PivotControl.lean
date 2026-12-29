import VertexControl

noncomputable section
namespace PentMix.Table.Local
open Five.Sample
variable {p : Verts}

def Box (p : Verts) :=
  (∀ i, Near (p i) (point i) (1/10^8)) ∧ Near (centroid (region p)) fixedG (1/10^8)

theorem Tight.box (h : Tight p) : Box p := by
  constructor
  · intro i j
    exact (h i j).trans (by norm_num)
  intro i
  exact (h.center i).trans (by unfold rho; norm_num)

lemma Box.order (hp : Box p) : positive p := by
  have ho (i j k : Fin 5) (h : 1 ≤ det (point i) (point j) (point k)) :
      0 < det (p i) (p j) (p k) := by
    have hb := (abs_le.mp (det_error (hp.1 i) (hp.1 j) (hp.1 k)
      (smallPoint i) (smallPoint j) (smallPoint k) (by norm_num))).1
    linarith only [h,hb]
  refine ⟨ho 0 1 2 ?_,ho 0 1 3 ?_,ho 0 1 4 ?_,ho 0 2 3 ?_,ho 0 2 4 ?_,ho 0 3 4 ?_,
    ho 1 2 3 ?_,ho 1 2 4 ?_,ho 1 3 4 ?_,ho 2 3 4 ?_⟩
  all_goals norm_num [det,base0,base1,base2,base3,base4,a,b,c,d,x]

lemma Box.node (h : Box p) (i : Fin 5) : Near (p i) (point i) (1/10^7) :=
  fun j => (h.1 i j).trans (by norm_num)

def flag (p : Verts) (i j k : Fin 5) :=
  pivot (centroid (region p)) (p i) (p j) (p k)

lemma Box.flag_near (hp : Box p) (i j k : Fin 5) :
    Near (Local.flag p i j k) (Local.flag point i j k) (1/10^7) := by
  intro r
  have ha := abs_le.mp (hp.1 i r)
  have hb := abs_le.mp (hp.1 j r)
  have hc := abs_le.mp (hp.1 k r)
  have hg := abs_le.mp (hp.2 r)
  simp only [Local.flag,centroid_point,pivot,PiLp.add_apply,PiLp.sub_apply]
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hc,hg]

lemma Box.independent (hp : Box p) (i j k u v w : Fin 5)
    (h₁ : Small (flag point i j k)) (h₂ : Small (flag point u v w))
    (h₃ : 1/100 ≤ |det fixedG (flag point i j k) (flag point u v w)|) :
    det (centroid (region p)) (flag p i j k) (flag p u v w) ≠ 0 := by
  have hs : Small fixedG := by
    intro j
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> norm_num [fixedG]
  have hg : Near (centroid (region p)) fixedG (1/10^7) := fun j => (hp.2 j).trans (by norm_num)
  have ht := det_error hg (hp.flag_near i j k) (hp.flag_near u v w) hs h₁ h₂ (by norm_num)
  intro he
  rw [he,zero_sub,abs_neg] at ht
  linarith only [ht,h₃]

lemma Box.pivot3 (hp : Box p) :
    det (centroid (region p)) (flag p 1 0 3) (flag p 1 2 3) ≠ 0 := by
  apply hp.independent
  · intro j; rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
      norm_num [flag,pivot,centroid_point,fixedG,base0,base1,base3,a,b,d,PiLp.add_apply,PiLp.sub_apply]
  · intro j; rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
      norm_num [flag,pivot,centroid_point,fixedG,base1,base2,base3,b,c,d,PiLp.add_apply,PiLp.sub_apply]
  norm_num [det,flag,pivot,centroid_point,fixedG,base0,base1,base2,base3,a,b,c,d,
    PiLp.add_apply,PiLp.sub_apply]

lemma Box.pivot5 (hp : Box p) :
    det (centroid (region p)) (flag p 0 1 2) (flag p 0 2 3) ≠ 0 := by
  apply hp.independent
  · intro j; rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
      norm_num [flag,pivot,centroid_point,fixedG,base0,base1,base2,a,b,c,PiLp.add_apply,PiLp.sub_apply]
  · intro j; rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
      norm_num [flag,pivot,centroid_point,fixedG,base0,base2,base3,a,c,d,PiLp.add_apply,PiLp.sub_apply]
  norm_num [det,flag,pivot,centroid_point,fixedG,base0,base1,base2,base3,a,b,c,d,
    PiLp.add_apply,PiLp.sub_apply]

end PentMix.Table.Local
