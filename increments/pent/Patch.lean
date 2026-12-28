import Gauge
import ConvexFive
import ThreeExample

/- Nearby shapes are parametrized by all ten real vertex coordinates. -/
noncomputable section
open Set Filter Topology
namespace PentMix.Table.Local

abbrev Verts := Fin 5 → E
abbrev Nodes := Fin 8 → E

def region (p : Verts) := hull5 (p 0) (p 1) (p 2) (p 3) (p 4)
def positive (p : Verts) := CCW (p 0) (p 1) (p 2) (p 3) (p 4)
def point : Verts := ![Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
def fixedG := Five.Sample.V (-1/5) (13/15)
lemma base0 : point 0 = Five.Sample.a := rfl
lemma base1 : point 1 = Five.Sample.b := rfl
lemma base2 : point 2 = Five.Sample.c := rfl
lemma base3 : point 3 = Five.Sample.d := rfl
lemma base4 : point 4 = Five.Sample.x := rfl

lemma at_point : positive point := Five.Sample.ordered

lemma centroid_point : centroid (region point) = fixedG := Five.Sample.mean

lemma opens {X : Type} [TopologicalSpace X] (o : X)
    {u v w : X → E} (hu : ContinuousAt u o) (hv : ContinuousAt v o) (hw : ContinuousAt w o)
    (h : 0 < det (u o) (v o) (w o)) : ∀ᶠ z in 𝓝 o, 0 < det (u z) (v z) (w z) := by
  have hc : ContinuousAt (fun z => det (u z) (v z) (w z)) o := by unfold det; fun_prop
  exact hc.eventually (lt_mem_nhds h)

lemma near_positive : ∀ᶠ p in 𝓝 point, positive p := by
  have h := at_point
  have e (i j k : Fin 5) (ht : 0 < det (point i) (point j) (point k)) :=
    opens point (continuous_apply i).continuousAt (continuous_apply j).continuousAt
      (continuous_apply k).continuousAt ht
  filter_upwards [e 0 1 2 h.abc,e 0 1 3 h.abd,e 0 1 4 h.abe,
    e 0 2 3 h.acd,e 0 2 4 h.ace,e 0 3 4 h.ade,e 1 2 3 h.bcd,
    e 1 2 4 h.bce,e 1 3 4 h.bde,e 2 3 4 h.cde] with p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩

lemma center_cont : ContinuousAt (fun p => centroid (region p)) point := by
  let F (p : Verts) := (1/3:ℝ) • (p 0 + fanLeft (p 0) (p 1) (p 2) (p 3) (p 4) +
    fanRight (p 0) (p 1) (p 2) (p 3) (p 4))
  have ht := at_point.cycle.twice_pos.ne'
  have hc : ContinuousAt F point := by
    unfold F fanLeft fanRight blend
    have hd : ContinuousAt (fun p : Verts => twice (p 0) (p 1) (p 2) (p 3) (p 4)) point := by
      unfold twice det; fun_prop
    have hl : ContinuousAt (fun p : Verts => det (p 0) (p 1) (p 2)) point := by
      unfold det; fun_prop
    have hr : ContinuousAt (fun p : Verts => det (p 0) (p 3) (p 4)) point := by
      unfold det; fun_prop
    have hu := hl.div hd ht
    have hv := hr.div hd ht
    have ha (i : Fin 5) : ContinuousAt (fun p : Verts => p i) point := (continuous_apply i).continuousAt
    exact (show ContinuousAt (fun _ : Verts => (1/3:ℝ)) point from continuousAt_const).smul (((ha 0).add ((hu.smul (ha 1)).add
      (((show ContinuousAt (fun _ : Verts => (1:ℝ)) point from continuousAt_const).sub hu).smul (ha 3)))).add ((hv.smul (ha 4)).add
      (((show ContinuousAt (fun _ : Verts => (1:ℝ)) point from continuousAt_const).sub hv).smul (ha 2))))
  apply hc.congr_of_eventuallyEq
  filter_upwards [near_positive] with p hp
  unfold F
  rw [hp.cycle.fan_sum hp.isPentagon,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num
  rfl

lemma inner {p : Verts} {a b c u : E} (hp : positive p)
    (ha : a ∈ region p) (hb : b ∈ region p) (hc : c ∈ region p)
    (ht : 0 < det a b c) (h₁ : 0 < det a b u) (h₂ : 0 < det b c u)
    (h₃ : 0 < det c a u) : u ∈ region p := by
  obtain ⟨t,hu,he⟩ := (cell_pos ht).mpr ⟨h₂.le,h₃.le,h₁.le⟩
  exact he ▸ pt_mem hp.isPentagon.2.1 ha hb hc hu

lemma det_away {X : Type} [TopologicalSpace X] (o : X)
    {u v w : X → E} (hu : ContinuousAt u o) (hv : ContinuousAt v o) (hw : ContinuousAt w o)
    (h : det (u o) (v o) (w o) ≠ 0) : ∀ᶠ z in 𝓝 o, det (u z) (v z) (w z) ≠ 0 := by
  have hc : ContinuousAt (fun z => det (u z) (v z) (w z)) o := by unfold det; fun_prop
  exact hc.eventually_ne h

end PentMix.Table.Local
