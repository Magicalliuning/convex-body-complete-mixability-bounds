import Patch
noncomputable section
open Set Filter Topology
namespace PentMix.Table.Local.P3

set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

def sample : Nodes := ![Five.Sample.a,
  Five.Sample.b,
  Five.Sample.c,
  Five.Sample.d,
  Five.Sample.x,
  Five.Sample.V (-3/5) (3/5),
  Five.Sample.V (2/5) (8/5),
  Five.Sample.V (7/5) (3/5)]

@[simp] lemma sample0 : sample 0 = Five.Sample.a := rfl
@[simp] lemma sample1 : sample 1 = Five.Sample.b := rfl
@[simp] lemma sample2 : sample 2 = Five.Sample.c := rfl
@[simp] lemma sample3 : sample 3 = Five.Sample.d := rfl
@[simp] lemma sample4 : sample 4 = Five.Sample.x := rfl
@[simp] lemma sample5 : sample 5 = Five.Sample.V (-3/5) (3/5) := rfl
@[simp] lemma sample6 : sample 6 = Five.Sample.V (2/5) (8/5) := rfl
@[simp] lemma sample7 : sample 7 = Five.Sample.V (7/5) (3/5) := rfl

def L0 (P : Nodes) (z : Fin 13 → ℝ) :=
  (0 + (-z 0) + 0) / det (P 0) (P 1) (P 6) +
    ((-z 8) + 0 + z 4) / det (P 2) (P 6) (P 3) +
    (0 + 0 + (-z 7)) / det (P 5) (P 3) (P 1)
def L1 (P : Nodes) (z : Fin 13 → ℝ) :=
  (z 8 + (-z 0) + 0) / det (P 0) (P 3) (P 6) +
    (0 + 0 + 0) / det (P 2) (P 1) (P 3) +
    (0 + 0 + z 12) / det (P 5) (P 6) (P 1)
def L2 (P : Nodes) (z : Fin 13 → ℝ) :=
  (0 + 0 + 0) / det (P 0) (P 1) (P 3) +
    (0 + 0 + z 4) / det (P 2) (P 6) (P 1) +
    (z 8 + (-z 12) + (-z 7)) / det (P 5) (P 3) (P 6)
def L3 (P : Nodes) (z : Fin 13 → ℝ) :=
  (0 + 0 + 0) / det (P 0) (P 1) (P 3) +
    (z 8 + (-z 4) + 0) / det (P 2) (P 3) (P 6) +
    (0 + 0 + z 12) / det (P 5) (P 6) (P 1)
def L4 (P : Nodes) (z : Fin 13 → ℝ) :=
  (0 + (-z 0) + 0) / det (P 0) (P 1) (P 6) +
    (0 + 0 + 0) / det (P 2) (P 3) (P 1) +
    ((-z 8) + z 7 + z 12) / det (P 5) (P 6) (P 3)
def L5 (P : Nodes) (z : Fin 13 → ℝ) :=
  (0 + 0 + z 0) / det (P 0) (P 6) (P 1) +
    (z 9 + (-z 5) + 0) / det (P 2) (P 3) (P 7) +
    (0 + z 10 + 0) / det (P 5) (P 1) (P 4)
def L6 (P : Nodes) (z : Fin 13 → ℝ) :=
  (0 + (-z 1) + 0) / det (P 0) (P 1) (P 7) +
    (0 + 0 + z 4) / det (P 2) (P 6) (P 1) +
    (z 6 + z 10 + (-z 7)) / det (P 5) (P 3) (P 4)
def L7 (P : Nodes) (z : Fin 13 → ℝ) :=
  (z 9 + (-z 1) + 0) / det (P 0) (P 3) (P 7) +
    (0 + (-z 3) + 0) / det (P 2) (P 1) (P 4) +
    (0 + 0 + z 12) / det (P 5) (P 6) (P 1)
def L8 (P : Nodes) (z : Fin 13 → ℝ) :=
  (z 6 + (-z 2) + 0) / det (P 0) (P 3) (P 4) +
    (0 + (-z 5) + 0) / det (P 2) (P 1) (P 7) +
    (0 + 0 + z 12) / det (P 5) (P 6) (P 1)
def L9 (P : Nodes) (z : Fin 13 → ℝ) :=
  (0 + (-z 1) + 0) / det (P 0) (P 1) (P 7) +
    (z 6 + (-z 3) + 0) / det (P 2) (P 3) (P 4) +
    (0 + 0 + z 12) / det (P 5) (P 6) (P 1)
def L10 (P : Nodes) (z : Fin 13 → ℝ) :=
  (0 + (-z 2) + 0) / det (P 0) (P 1) (P 4) +
    (z 9 + (-z 5) + 0) / det (P 2) (P 3) (P 7) +
    (0 + 0 + z 12) / det (P 5) (P 6) (P 1)
def L11 (P : Nodes) (z : Fin 13 → ℝ) :=
  (0 + (-z 1) + 0) / det (P 0) (P 1) (P 7) +
    (0 + 0 + 0) / det (P 2) (P 3) (P 1) +
    ((-z 11) + z 10 + z 12) / det (P 5) (P 6) (P 4)
def L12 (P : Nodes) (z : Fin 13 → ℝ) :=
  ((-z 11) + (-z 2) + z 0) / det (P 0) (P 6) (P 4) +
    (0 + (-z 5) + 0) / det (P 2) (P 1) (P 7) +
    (0 + 0 + (-z 7)) / det (P 5) (P 3) (P 1)
def L13 (_P : Nodes) (z : Fin 13 → ℝ) :=
  -(0 + 0 + 0 + z 6 + (-z 2))

def system (P : Nodes) (z : Fin 13 → ℝ) : Prop :=
  0 ≤ L0 P z ∧
  0 ≤ L1 P z ∧
  0 ≤ L2 P z ∧
  0 ≤ L3 P z ∧
  0 ≤ L4 P z ∧
  0 ≤ L5 P z ∧
  0 ≤ L6 P z ∧
  0 ≤ L7 P z ∧
  0 ≤ L8 P z ∧
  0 ≤ L9 P z ∧
  0 ≤ L10 P z ∧
  0 ≤ L11 P z ∧
  0 ≤ L12 P z ∧
  0 ≤ L13 P z

lemma stab0 : Stable sample (fun P z => 0 ≤ L0 P z) := by
  apply Stable.of_cost sample L0
  · intro P z t
    simp only [L0,Pi.smul_apply,smul_eq_mul]
    ring
  intro z
  unfold L0 det
  fun_prop (disch := norm_num [Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one])

lemma stab1 : Stable sample (fun P z => 0 ≤ L1 P z) := by
  apply Stable.of_cost sample L1
  · intro P z t
    simp only [L1,Pi.smul_apply,smul_eq_mul]
    ring
  intro z
  unfold L1 det
  fun_prop (disch := norm_num [Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one])

lemma stab2 : Stable sample (fun P z => 0 ≤ L2 P z) := by
  apply Stable.of_cost sample L2
  · intro P z t
    simp only [L2,Pi.smul_apply,smul_eq_mul]
    ring
  intro z
  unfold L2 det
  fun_prop (disch := norm_num [Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one])

lemma stab3 : Stable sample (fun P z => 0 ≤ L3 P z) := by
  apply Stable.of_cost sample L3
  · intro P z t
    simp only [L3,Pi.smul_apply,smul_eq_mul]
    ring
  intro z
  unfold L3 det
  fun_prop (disch := norm_num [Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one])

lemma stab4 : Stable sample (fun P z => 0 ≤ L4 P z) := by
  apply Stable.of_cost sample L4
  · intro P z t
    simp only [L4,Pi.smul_apply,smul_eq_mul]
    ring
  intro z
  unfold L4 det
  fun_prop (disch := norm_num [Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one])

lemma stab5 : Stable sample (fun P z => 0 ≤ L5 P z) := by
  apply Stable.of_cost sample L5
  · intro P z t
    simp only [L5,Pi.smul_apply,smul_eq_mul]
    ring
  intro z
  unfold L5 det
  fun_prop (disch := norm_num [Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one])

lemma stab6 : Stable sample (fun P z => 0 ≤ L6 P z) := by
  apply Stable.of_cost sample L6
  · intro P z t
    simp only [L6,Pi.smul_apply,smul_eq_mul]
    ring
  intro z
  unfold L6 det
  fun_prop (disch := norm_num [Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one])

lemma stab7 : Stable sample (fun P z => 0 ≤ L7 P z) := by
  apply Stable.of_cost sample L7
  · intro P z t
    simp only [L7,Pi.smul_apply,smul_eq_mul]
    ring
  intro z
  unfold L7 det
  fun_prop (disch := norm_num [Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one])

lemma stab8 : Stable sample (fun P z => 0 ≤ L8 P z) := by
  apply Stable.of_cost sample L8
  · intro P z t
    simp only [L8,Pi.smul_apply,smul_eq_mul]
    ring
  intro z
  unfold L8 det
  fun_prop (disch := norm_num [Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one])

lemma stab9 : Stable sample (fun P z => 0 ≤ L9 P z) := by
  apply Stable.of_cost sample L9
  · intro P z t
    simp only [L9,Pi.smul_apply,smul_eq_mul]
    ring
  intro z
  unfold L9 det
  fun_prop (disch := norm_num [Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one])

lemma stab10 : Stable sample (fun P z => 0 ≤ L10 P z) := by
  apply Stable.of_cost sample L10
  · intro P z t
    simp only [L10,Pi.smul_apply,smul_eq_mul]
    ring
  intro z
  unfold L10 det
  fun_prop (disch := norm_num [Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one])

lemma stab11 : Stable sample (fun P z => 0 ≤ L11 P z) := by
  apply Stable.of_cost sample L11
  · intro P z t
    simp only [L11,Pi.smul_apply,smul_eq_mul]
    ring
  intro z
  unfold L11 det
  fun_prop (disch := norm_num [Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one])

lemma stab12 : Stable sample (fun P z => 0 ≤ L12 P z) := by
  apply Stable.of_cost sample L12
  · intro P z t
    simp only [L12,Pi.smul_apply,smul_eq_mul]
    ring
  intro z
  unfold L12 det
  fun_prop (disch := norm_num [Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one])

lemma stab13 : Stable sample (fun P z => 0 ≤ L13 P z) := by
  apply Stable.of_cost sample L13
  · intro P z t
    simp only [L13,Pi.smul_apply,smul_eq_mul]
    ring
  intro z
  unfold L13
  fun_prop

lemma stable : Stable sample system := by
  exact stab0.and (stab1.and (stab2.and (stab3.and (stab4.and (stab5.and (stab6.and (stab7.and (stab8.and (stab9.and (stab10.and (stab11.and (stab12.and (stab13)))))))))))))

theorem strict (z : Fin 13 → ℝ) (hz : system sample z) : z = 0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := hz
  norm_num [L0,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  norm_num [L1,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  norm_num [L2,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  norm_num [L3,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one] at h3
  norm_num [L4,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one] at h4
  norm_num [L5,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one] at h5
  norm_num [L6,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one] at h6
  norm_num [L7,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one] at h7
  norm_num [L8,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one] at h8
  norm_num [L9,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one] at h9
  norm_num [L10,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one] at h10
  norm_num [L11,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one] at h11
  norm_num [L12,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one] at h12
  norm_num [L13] at h13
  ring_nf at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  funext i
  change z i = 0
  fin_cases i
  · change z 0 = 0; linarith
  · change z 1 = 0; linarith
  · change z 2 = 0; linarith
  · change z 3 = 0; linarith
  · change z 4 = 0; linarith
  · change z 5 = 0; linarith
  · change z 6 = 0; linarith
  · change z 7 = 0; linarith
  · change z 8 = 0; linarith
  · change z 9 = 0; linarith
  · change z 10 = 0; linarith
  · change z 11 = 0; linarith
  · change z 12 = 0; linarith

end PentMix.Table.Local.P3

