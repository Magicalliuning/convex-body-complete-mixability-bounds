import Distribution
import ConvexFive
import Statement

/- The transfer on a concrete pentagon. All coordinates are exact. -/
noncomputable section
namespace PentMix.Table.Five.Sample

def V (u v : ℝ) : E := WithLp.toLp 2 ![u,v]
def a := V 0 2
def b := V (-4) 1
def c := V 0 0
def d := V 3 0
def x := V 2 1
def s := V 0 (4/3)
def K := hull5 a b c d x
def k : Split := ⟨1/6,0,19/28,0,19/28⟩

@[simp] lemma fst (u v : ℝ) : V u v 0 = u := rfl
@[simp] lemma snd (u v : ℝ) : V u v 1 = v := rfl

lemma ordered : CCW a b c d x := by
  constructor <;> norm_num [det,a,b,c,d,x]

lemma member : s ∈ K := by
  have hv : s = blend a c (2/3) := by
    ext i
    fin_cases i <;> norm_num [s,blend,a,c,PiLp.add_apply,PiLp.smul_apply]
  rw [hv]
  exact blend_mem ordered.isPentagon.2.1 ordered.cycle.mem ordered.cycle.next.next.mem
    (by constructor <;> norm_num)

lemma mean : centroid K = V (-1/5) (13/15) := by
  ext i
  have h := ordered.cycle.mean ordered.isPentagon i
  change twice a b c d x * (3 * centroid K i) = _ at h
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
    norm_num [twice,det,a,b,c,d,x] at h ⊢ <;> linarith

lemma different : a+b+c+d+x ≠ 5 • centroid K := by
  rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
  intro h
  have h' := congrArg (fun v : E => v 0) h
  norm_num [a,b,c,d,x,PiLp.add_apply,PiLp.smul_apply] at h'

set_option maxHeartbeats 800000 in
lemma fit : (k.weights a b c d s x (5/6) (2/3)).ready 2 := by
  norm_num [Split.weights,k,Mass.ready,det,a,b,c,d,s,x]

theorem result : IsPentagon K ∧ a+b+c+d+x ≠ 5 • centroid K ∧ Published K 5 := by
  refine ⟨ordered.isPentagon,different,(published_iff ordered.isPentagon 5).mpr ?_⟩
  exact split_five ordered.isPentagon ordered.cycle member
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by norm_num [det,a,b,s]) (by norm_num [det,c,d,s])
    (by ext i; fin_cases i <;> norm_num [moved,a,d,s,x,PiLp.add_apply,PiLp.smul_apply])
    k fit

/-- The single-sector upper bound of the earlier four-omission formula
fails here, for this choice of frame. -/
lemma sector : 2 < (k.weights a b c d s x (5/6) (2/3)).bc := by
  norm_num [Split.weights,k,det,a,b,c,d,s,x]

end PentMix.Table.Five.Sample

namespace PentMix.Table.Five.Sample
lemma prior_debit_negative :
    let W := det a b c + det a c d
    let r := det a d x
    let t : ℝ := 5/6 + 2/3
    (W-4*r+5*r*t)*W-(3*W-2*r+5*r*t)*det b c s < 0 := by
  norm_num [det,a,b,c,d,x,s]
end PentMix.Table.Five.Sample
