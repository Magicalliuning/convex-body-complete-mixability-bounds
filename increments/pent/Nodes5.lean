import Cone5
noncomputable section
open Set Filter Topology
namespace PentMix.Table.Local.P5

set_option maxHeartbeats 450000
set_option maxRecDepth 4096

def nodes (p : Verts) : Nodes := ![p 0,
  p 1,
  p 2,
  p 3,
  p 4,
  (1/2:ℝ) • ((5:ℝ) • centroid (region p) - p 0 - p 2 - p 4),
  (1/1:ℝ) • ((5:ℝ) • centroid (region p) - p 0 - p 1 - p 2 - p 3),
  p 2]

@[simp] lemma node0 (p : Verts) : nodes p 0 = p 0 := rfl
@[simp] lemma node1 (p : Verts) : nodes p 1 = p 1 := rfl
@[simp] lemma node2 (p : Verts) : nodes p 2 = p 2 := rfl
@[simp] lemma node3 (p : Verts) : nodes p 3 = p 3 := rfl
@[simp] lemma node4 (p : Verts) : nodes p 4 = p 4 := rfl
@[simp] lemma node5 (p : Verts) : nodes p 5 = (1/2:ℝ) • ((5:ℝ) • centroid (region p) - p 0 - p 2 - p 4) := rfl
@[simp] lemma node6 (p : Verts) : nodes p 6 = (1/1:ℝ) • ((5:ℝ) • centroid (region p) - p 0 - p 1 - p 2 - p 3) := rfl
@[simp] lemma node7 (p : Verts) : nodes p 7 = p 2 := rfl

lemma continuous : ContinuousAt nodes point := by
  have hc := center_cont
  rw [continuousAt_pi]
  intro i
  fin_cases i
  · change ContinuousAt (fun p : Verts => p 0) point
    exact (continuous_apply 0).continuousAt
  · change ContinuousAt (fun p : Verts => p 1) point
    exact (continuous_apply 1).continuousAt
  · change ContinuousAt (fun p : Verts => p 2) point
    exact (continuous_apply 2).continuousAt
  · change ContinuousAt (fun p : Verts => p 3) point
    exact (continuous_apply 3).continuousAt
  · change ContinuousAt (fun p : Verts => p 4) point
    exact (continuous_apply 4).continuousAt
  · change ContinuousAt (fun p : Verts => (1/2:ℝ) • ((5:ℝ) • centroid (region p) - p 0 - p 2 - p 4)) point
    exact (show ContinuousAt (fun _ : Verts => (1/2:ℝ)) point from continuousAt_const).smul
      (((((show ContinuousAt (fun _ : Verts => (5:ℝ)) point from continuousAt_const).smul hc).sub (continuous_apply 0).continuousAt).sub (continuous_apply 2).continuousAt).sub (continuous_apply 4).continuousAt)
  · change ContinuousAt (fun p : Verts => (1/1:ℝ) • ((5:ℝ) • centroid (region p) - p 0 - p 1 - p 2 - p 3)) point
    exact (show ContinuousAt (fun _ : Verts => (1/1:ℝ)) point from continuousAt_const).smul
      ((((((show ContinuousAt (fun _ : Verts => (5:ℝ)) point from continuousAt_const).smul hc).sub (continuous_apply 0).continuousAt).sub (continuous_apply 1).continuousAt).sub (continuous_apply 2).continuousAt).sub (continuous_apply 3).continuousAt)
  · change ContinuousAt (fun p : Verts => p 2) point
    exact (continuous_apply 2).continuousAt

lemma base : nodes point = sample := by
  funext i
  fin_cases i
  · change nodes point 0 = sample 0
    rw [node0,sample0]
    exact base0
  · change nodes point 1 = sample 1
    rw [node1,sample1]
    exact base1
  · change nodes point 2 = sample 2
    rw [node2,sample2]
    exact base2
  · change nodes point 3 = sample 3
    rw [node3,sample3]
    exact base3
  · change nodes point 4 = sample 4
    rw [node4,sample4]
    exact base4
  · change nodes point 5 = sample 5
    rw [node5,centroid_point,sample5]
    ext j
    fin_cases j <;> norm_num [fixedG,base0,base1,base2,base3,base4,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x,PiLp.smul_apply,PiLp.sub_apply]
  · change nodes point 6 = sample 6
    rw [node6,centroid_point,sample6]
    ext j
    fin_cases j <;> norm_num [fixedG,base0,base1,base2,base3,base4,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x,PiLp.smul_apply,PiLp.sub_apply]
  · change nodes point 7 = sample 7
    rw [node7,sample7]
    exact base2

lemma node_cont (i : Fin 8) : ContinuousAt (fun p => nodes p i) point :=
  (continuousAt_pi.mp continuous) i

lemma mem5 : ∀ᶠ p in 𝓝 point, nodes p 5 ∈ region p := by
  have h0 := opens point (node_cont 0) (node_cont 1) (node_cont 5)
    (by rw [base]; norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  have h1 := opens point (node_cont 1) (node_cont 2) (node_cont 5)
    (by rw [base]; norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  have h2 := opens point (node_cont 2) (node_cont 0) (node_cont 5)
    (by rw [base]; norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  filter_upwards [near_positive,h0,h1,h2] with p hp ha hb hc
  exact inner hp hp.cycle.mem hp.cycle.next.mem hp.cycle.next.next.mem hp.abc ha hb hc

lemma mem6 : ∀ᶠ p in 𝓝 point, nodes p 6 ∈ region p := by
  have h0 := opens point (node_cont 0) (node_cont 1) (node_cont 6)
    (by rw [base]; norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  have h1 := opens point (node_cont 1) (node_cont 3) (node_cont 6)
    (by rw [base]; norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  have h2 := opens point (node_cont 3) (node_cont 0) (node_cont 6)
    (by rw [base]; norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  filter_upwards [near_positive,h0,h1,h2] with p hp ha hb hc
  exact inner hp hp.cycle.mem hp.cycle.next.mem hp.cycle.next.next.next.mem hp.abd ha hb hc

lemma regs : ∀ᶠ p in 𝓝 point, ∀ i, nodes p i ∈ region p := by
  filter_upwards [near_positive,mem5,mem6] with p hp h5 h6
  intro i
  fin_cases i
  · exact hp.cycle.mem
  · exact hp.cycle.next.mem
  · exact hp.cycle.next.next.mem
  · exact hp.cycle.next.next.next.mem
  · exact hp.cycle.next.next.next.next.mem
  · exact h5
  · exact h6
  · exact hp.cycle.next.next.mem

lemma col02455 (p : Verts) (hm : ∀ i, nodes p i ∈ region p) :
    ![nodes p 0,nodes p 2,nodes p 4,nodes p 5,nodes p 5] ∈ Dual.slice 5 (region p) (5 • centroid (region p)) := by
  constructor
  · intro i
    fin_cases i
    · exact hm 0
    · exact hm 2
    · exact hm 4
    · exact hm 5
    · exact hm 5
  rw [Fin.sum_univ_five]
  change nodes p 0 + nodes p 2 + nodes p 4 + nodes p 5 + nodes p 5 = _
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  ext i
  simp only [node0,node2,node4,node5,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

lemma col13206 (p : Verts) (hm : ∀ i, nodes p i ∈ region p) :
    ![nodes p 1,nodes p 3,nodes p 2,nodes p 0,nodes p 6] ∈ Dual.slice 5 (region p) (5 • centroid (region p)) := by
  constructor
  · intro i
    fin_cases i
    · exact hm 1
    · exact hm 3
    · exact hm 2
    · exact hm 0
    · exact hm 6
  rw [Fin.sum_univ_five]
  change nodes p 1 + nodes p 3 + nodes p 2 + nodes p 0 + nodes p 6 = _
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  ext i
  simp only [node1,node3,node2,node0,node6,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

lemma col20613 (p : Verts) (hm : ∀ i, nodes p i ∈ region p) :
    ![nodes p 2,nodes p 0,nodes p 6,nodes p 1,nodes p 3] ∈ Dual.slice 5 (region p) (5 • centroid (region p)) := by
  constructor
  · intro i
    fin_cases i
    · exact hm 2
    · exact hm 0
    · exact hm 6
    · exact hm 1
    · exact hm 3
  rw [Fin.sum_univ_five]
  change nodes p 2 + nodes p 0 + nodes p 6 + nodes p 1 + nodes p 3 = _
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  ext i
  simp only [node2,node0,node6,node1,node3,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

lemma col36012 (p : Verts) (hm : ∀ i, nodes p i ∈ region p) :
    ![nodes p 3,nodes p 6,nodes p 0,nodes p 1,nodes p 2] ∈ Dual.slice 5 (region p) (5 • centroid (region p)) := by
  constructor
  · intro i
    fin_cases i
    · exact hm 3
    · exact hm 6
    · exact hm 0
    · exact hm 1
    · exact hm 2
  rw [Fin.sum_univ_five]
  change nodes p 3 + nodes p 6 + nodes p 0 + nodes p 1 + nodes p 2 = _
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  ext i
  simp only [node3,node6,node0,node1,node2,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

lemma col61203 (p : Verts) (hm : ∀ i, nodes p i ∈ region p) :
    ![nodes p 6,nodes p 1,nodes p 2,nodes p 0,nodes p 3] ∈ Dual.slice 5 (region p) (5 • centroid (region p)) := by
  constructor
  · intro i
    fin_cases i
    · exact hm 6
    · exact hm 1
    · exact hm 2
    · exact hm 0
    · exact hm 3
  rw [Fin.sum_univ_five]
  change nodes p 6 + nodes p 1 + nodes p 2 + nodes p 0 + nodes p 3 = _
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  ext i
  simp only [node6,node1,node2,node0,node3,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

lemma col31206 (p : Verts) (hm : ∀ i, nodes p i ∈ region p) :
    ![nodes p 3,nodes p 1,nodes p 2,nodes p 0,nodes p 6] ∈ Dual.slice 5 (region p) (5 • centroid (region p)) := by
  constructor
  · intro i
    fin_cases i
    · exact hm 3
    · exact hm 1
    · exact hm 2
    · exact hm 0
    · exact hm 6
  rw [Fin.sum_univ_five]
  change nodes p 3 + nodes p 1 + nodes p 2 + nodes p 0 + nodes p 6 = _
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  ext i
  simp only [node3,node1,node2,node0,node6,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

lemma col60321 (p : Verts) (hm : ∀ i, nodes p i ∈ region p) :
    ![nodes p 6,nodes p 0,nodes p 3,nodes p 2,nodes p 1] ∈ Dual.slice 5 (region p) (5 • centroid (region p)) := by
  constructor
  · intro i
    fin_cases i
    · exact hm 6
    · exact hm 0
    · exact hm 3
    · exact hm 2
    · exact hm 1
  rw [Fin.sum_univ_five]
  change nodes p 6 + nodes p 0 + nodes p 3 + nodes p 2 + nodes p 1 = _
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  ext i
  simp only [node6,node0,node3,node2,node1,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

lemma col60312 (p : Verts) (hm : ∀ i, nodes p i ∈ region p) :
    ![nodes p 6,nodes p 0,nodes p 3,nodes p 1,nodes p 2] ∈ Dual.slice 5 (region p) (5 • centroid (region p)) := by
  constructor
  · intro i
    fin_cases i
    · exact hm 6
    · exact hm 0
    · exact hm 3
    · exact hm 1
    · exact hm 2
  rw [Fin.sum_univ_five]
  change nodes p 6 + nodes p 0 + nodes p 3 + nodes p 1 + nodes p 2 = _
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  ext i
  simp only [node6,node0,node3,node1,node2,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

lemma col31026 (p : Verts) (hm : ∀ i, nodes p i ∈ region p) :
    ![nodes p 3,nodes p 1,nodes p 0,nodes p 2,nodes p 6] ∈ Dual.slice 5 (region p) (5 • centroid (region p)) := by
  constructor
  · intro i
    fin_cases i
    · exact hm 3
    · exact hm 1
    · exact hm 0
    · exact hm 2
    · exact hm 6
  rw [Fin.sum_univ_five]
  change nodes p 3 + nodes p 1 + nodes p 0 + nodes p 2 + nodes p 6 = _
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  ext i
  simp only [node3,node1,node0,node2,node6,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

lemma col13602 (p : Verts) (hm : ∀ i, nodes p i ∈ region p) :
    ![nodes p 1,nodes p 3,nodes p 6,nodes p 0,nodes p 2] ∈ Dual.slice 5 (region p) (5 • centroid (region p)) := by
  constructor
  · intro i
    fin_cases i
    · exact hm 1
    · exact hm 3
    · exact hm 6
    · exact hm 0
    · exact hm 2
  rw [Fin.sum_univ_five]
  change nodes p 1 + nodes p 3 + nodes p 6 + nodes p 0 + nodes p 2 = _
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  ext i
  simp only [node1,node3,node6,node0,node2,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

lemma col26013 (p : Verts) (hm : ∀ i, nodes p i ∈ region p) :
    ![nodes p 2,nodes p 6,nodes p 0,nodes p 1,nodes p 3] ∈ Dual.slice 5 (region p) (5 • centroid (region p)) := by
  constructor
  · intro i
    fin_cases i
    · exact hm 2
    · exact hm 6
    · exact hm 0
    · exact hm 1
    · exact hm 3
  rw [Fin.sum_univ_five]
  change nodes p 2 + nodes p 6 + nodes p 0 + nodes p 1 + nodes p 3 = _
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  ext i
  simp only [node2,node6,node0,node1,node3,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

lemma col13026 (p : Verts) (hm : ∀ i, nodes p i ∈ region p) :
    ![nodes p 1,nodes p 3,nodes p 0,nodes p 2,nodes p 6] ∈ Dual.slice 5 (region p) (5 • centroid (region p)) := by
  constructor
  · intro i
    fin_cases i
    · exact hm 1
    · exact hm 3
    · exact hm 0
    · exact hm 2
    · exact hm 6
  rw [Fin.sum_univ_five]
  change nodes p 1 + nodes p 3 + nodes p 0 + nodes p 2 + nodes p 6 = _
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  ext i
  simp only [node1,node3,node0,node2,node6,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

lemma col26310 (p : Verts) (hm : ∀ i, nodes p i ∈ region p) :
    ![nodes p 2,nodes p 6,nodes p 3,nodes p 1,nodes p 0] ∈ Dual.slice 5 (region p) (5 • centroid (region p)) := by
  constructor
  · intro i
    fin_cases i
    · exact hm 2
    · exact hm 6
    · exact hm 3
    · exact hm 1
    · exact hm 0
  rw [Fin.sum_univ_five]
  change nodes p 2 + nodes p 6 + nodes p 3 + nodes p 1 + nodes p 0 = _
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  ext i
  simp only [node2,node6,node3,node1,node0,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

lemma col23016 (p : Verts) (hm : ∀ i, nodes p i ∈ region p) :
    ![nodes p 2,nodes p 3,nodes p 0,nodes p 1,nodes p 6] ∈ Dual.slice 5 (region p) (5 • centroid (region p)) := by
  constructor
  · intro i
    fin_cases i
    · exact hm 2
    · exact hm 3
    · exact hm 0
    · exact hm 1
    · exact hm 6
  rw [Fin.sum_univ_five]
  change nodes p 2 + nodes p 3 + nodes p 0 + nodes p 1 + nodes p 6 = _
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  ext i
  simp only [node2,node3,node0,node1,node6,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

lemma col36201 (p : Verts) (hm : ∀ i, nodes p i ∈ region p) :
    ![nodes p 3,nodes p 6,nodes p 2,nodes p 0,nodes p 1] ∈ Dual.slice 5 (region p) (5 • centroid (region p)) := by
  constructor
  · intro i
    fin_cases i
    · exact hm 3
    · exact hm 6
    · exact hm 2
    · exact hm 0
    · exact hm 1
  rw [Fin.sum_univ_five]
  change nodes p 3 + nodes p 6 + nodes p 2 + nodes p 0 + nodes p 1 = _
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  ext i
  simp only [node3,node6,node2,node0,node1,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

lemma col30612 (p : Verts) (hm : ∀ i, nodes p i ∈ region p) :
    ![nodes p 3,nodes p 0,nodes p 6,nodes p 1,nodes p 2] ∈ Dual.slice 5 (region p) (5 • centroid (region p)) := by
  constructor
  · intro i
    fin_cases i
    · exact hm 3
    · exact hm 0
    · exact hm 6
    · exact hm 1
    · exact hm 2
  rw [Fin.sum_univ_five]
  change nodes p 3 + nodes p 0 + nodes p 6 + nodes p 1 + nodes p 2 = _
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  ext i
  simp only [node3,node0,node6,node1,node2,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

lemma col63201 (p : Verts) (hm : ∀ i, nodes p i ∈ region p) :
    ![nodes p 6,nodes p 3,nodes p 2,nodes p 0,nodes p 1] ∈ Dual.slice 5 (region p) (5 • centroid (region p)) := by
  constructor
  · intro i
    fin_cases i
    · exact hm 6
    · exact hm 3
    · exact hm 2
    · exact hm 0
    · exact hm 1
  rw [Fin.sum_univ_five]
  change nodes p 6 + nodes p 3 + nodes p 2 + nodes p 0 + nodes p 1 = _
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  ext i
  simp only [node6,node3,node2,node0,node1,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

lemma col30621 (p : Verts) (hm : ∀ i, nodes p i ∈ region p) :
    ![nodes p 3,nodes p 0,nodes p 6,nodes p 2,nodes p 1] ∈ Dual.slice 5 (region p) (5 • centroid (region p)) := by
  constructor
  · intro i
    fin_cases i
    · exact hm 3
    · exact hm 0
    · exact hm 6
    · exact hm 2
    · exact hm 1
  rw [Fin.sum_univ_five]
  change nodes p 3 + nodes p 0 + nodes p 6 + nodes p 2 + nodes p 1 = _
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  ext i
  simp only [node3,node0,node6,node2,node1,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

end PentMix.Table.Local.P5

