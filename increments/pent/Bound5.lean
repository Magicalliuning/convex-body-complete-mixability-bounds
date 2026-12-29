import ExplicitCore
noncomputable section
open Set Filter Topology
namespace PentMix.Table.Local.P5

set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

lemma n012 : 1/3 ≤ |det (sample 0) (sample 1) (sample 2)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n230 : 1/3 ≤ |det (sample 2) (sample 3) (sample 0)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n426 : 1/3 ≤ |det (sample 4) (sample 2) (sample 6)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n501 : 1/3 ≤ |det (sample 5) (sample 0) (sample 1)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n563 : 1/3 ≤ |det (sample 5) (sample 6) (sample 3)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n036 : 1/3 ≤ |det (sample 0) (sample 3) (sample 6)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n261 : 1/3 ≤ |det (sample 2) (sample 6) (sample 1)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n402 : 1/3 ≤ |det (sample 4) (sample 0) (sample 2)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n510 : 1/3 ≤ |det (sample 5) (sample 1) (sample 0)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n523 : 1/3 ≤ |det (sample 5) (sample 2) (sample 3)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n210 : 1/3 ≤ |det (sample 2) (sample 1) (sample 0)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n423 : 1/3 ≤ |det (sample 4) (sample 2) (sample 3)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n502 : 1/3 ≤ |det (sample 5) (sample 0) (sample 2)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n561 : 1/3 ≤ |det (sample 5) (sample 6) (sample 1)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n016 : 1/3 ≤ |det (sample 0) (sample 1) (sample 6)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n562 : 1/3 ≤ |det (sample 5) (sample 6) (sample 2)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n403 : 1/3 ≤ |det (sample 4) (sample 0) (sample 3)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n521 : 1/3 ≤ |det (sample 5) (sample 2) (sample 1)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n236 : 1/3 ≤ |det (sample 2) (sample 3) (sample 6)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n460 : 1/3 ≤ |det (sample 4) (sample 6) (sample 0)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n560 : 1/3 ≤ |det (sample 5) (sample 6) (sample 0)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n023 : 1/3 ≤ |det (sample 0) (sample 2) (sample 3)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n203 : 1/3 ≤ |det (sample 2) (sample 0) (sample 3)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n462 : 1/3 ≤ |det (sample 4) (sample 6) (sample 2)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n406 : 1/3 ≤ |det (sample 4) (sample 0) (sample 6)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n512 : 1/3 ≤ |det (sample 5) (sample 1) (sample 2)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]

lemma regular {P : Nodes} (h : Close P sample) : proper P := by
  exact ⟨close_ne h 0 1 2 n012,
    close_ne h 2 3 0 n230,
    close_ne h 4 2 6 n426,
    close_ne h 5 0 1 n501,
    close_ne h 5 6 3 n563,
    close_ne h 0 3 6 n036,
    close_ne h 2 6 1 n261,
    close_ne h 4 0 2 n402,
    close_ne h 5 1 0 n510,
    close_ne h 5 2 3 n523,
    close_ne h 2 1 0 n210,
    close_ne h 4 2 3 n423,
    close_ne h 5 0 2 n502,
    close_ne h 5 6 1 n561,
    close_ne h 0 1 6 n016,
    close_ne h 5 6 2 n562,
    close_ne h 4 0 3 n403,
    close_ne h 5 2 1 n521,
    close_ne h 2 3 6 n236,
    close_ne h 4 6 0 n460,
    close_ne h 5 6 0 n560,
    close_ne h 0 2 3 n023,
    close_ne h 2 0 3 n203,
    close_ne h 4 6 2 n462,
    close_ne h 4 0 6 n406,
    close_ne h 5 1 2 n512⟩

lemma pert0 {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) {m : ℝ} (hm : 0 < m)
    (hz : ∀ i, |z i| ≤ m)
    (ht : 0 ≤ L0 P z) : -(3*5*m/10000) ≤ L0 sample z := by
  have z0 : |(0:ℝ)| ≤ m := by rw [abs_zero];exact hm.le
  have zn (i) : |-z i| ≤ m := by rw [abs_neg];exact hz i
  have h0 := row_error h 0 1 2 n012 z0 z0 z0
  have h1 := row_error h 2 3 0 n230 z0 z0 z0
  have h2 := row_error h 4 2 6 n426 (hz 4) (zn 8) (zn 2)
  have h3 := row_error h 5 0 1 n501 z0 (hz 0) z0
  have h4 := row_error h 5 6 3 n563 (zn 7) (hz 6) (hz 9)
  unfold L0 at ht ⊢
  linarith only [ht,h0,h1,h2,h3,h4]

lemma pert1 {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) {m : ℝ} (hm : 0 < m)
    (hz : ∀ i, |z i| ≤ m)
    (ht : 0 ≤ L1 P z) : -(3*5*m/10000) ≤ L1 sample z := by
  have z0 : |(0:ℝ)| ≤ m := by rw [abs_zero];exact hm.le
  have zn (i) : |-z i| ≤ m := by rw [abs_neg];exact hz i
  have h0 := row_error h 0 3 6 n036 (hz 7) z0 z0
  have h1 := row_error h 2 6 1 n261 (zn 1) z0 (hz 4)
  have h2 := row_error h 4 0 2 n402 z0 (hz 2) z0
  have h3 := row_error h 5 1 0 n510 z0 z0 (zn 0)
  have h4 := row_error h 5 2 3 n523 z0 (hz 6) (zn 3)
  unfold L1 at ht ⊢
  linarith only [ht,h0,h1,h2,h3,h4]

lemma pert2 {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) {m : ℝ} (hm : 0 < m)
    (hz : ∀ i, |z i| ≤ m)
    (ht : 0 ≤ L2 P z) : -(3*5*m/10000) ≤ L2 sample z := by
  have z0 : |(0:ℝ)| ≤ m := by rw [abs_zero];exact hm.le
  have zn (i) : |-z i| ≤ m := by rw [abs_neg];exact hz i
  have h0 := row_error h 0 3 6 n036 (hz 7) z0 z0
  have h1 := row_error h 2 1 0 n210 z0 z0 z0
  have h2 := row_error h 4 2 3 n423 z0 (hz 5) (zn 2)
  have h3 := row_error h 5 0 2 n502 z0 (hz 3) z0
  have h4 := row_error h 5 6 1 n561 (zn 1) (hz 0) (hz 9)
  unfold L2 at ht ⊢
  linarith only [ht,h0,h1,h2,h3,h4]

lemma pert3 {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) {m : ℝ} (hm : 0 < m)
    (hz : ∀ i, |z i| ≤ m)
    (ht : 0 ≤ L3 P z) : -(3*5*m/10000) ≤ L3 sample z := by
  have z0 : |(0:ℝ)| ≤ m := by rw [abs_zero];exact hm.le
  have zn (i) : |-z i| ≤ m := by rw [abs_neg];exact hz i
  have h0 := row_error h 0 1 6 n016 (hz 1) z0 z0
  have h1 := row_error h 2 3 0 n230 z0 z0 z0
  have h2 := row_error h 4 2 3 n423 z0 (hz 5) (zn 2)
  have h3 := row_error h 5 0 1 n501 z0 (hz 0) z0
  have h4 := row_error h 5 6 2 n562 (zn 4) (hz 3) (hz 9)
  unfold L3 at ht ⊢
  linarith only [ht,h0,h1,h2,h3,h4]

lemma pert4 {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) {m : ℝ} (hm : 0 < m)
    (hz : ∀ i, |z i| ≤ m)
    (ht : 0 ≤ L4 P z) : -(3*5*m/10000) ≤ L4 sample z := by
  have z0 : |(0:ℝ)| ≤ m := by rw [abs_zero];exact hm.le
  have zn (i) : |-z i| ≤ m := by rw [abs_neg];exact hz i
  have h0 := row_error h 0 3 6 n036 (hz 7) z0 z0
  have h1 := row_error h 2 1 0 n210 z0 z0 z0
  have h2 := row_error h 4 0 3 n403 z0 (hz 5) z0
  have h3 := row_error h 5 2 1 n521 z0 (hz 0) (zn 3)
  have h4 := row_error h 5 6 2 n562 (zn 4) (hz 3) (hz 9)
  unfold L4 at ht ⊢
  linarith only [ht,h0,h1,h2,h3,h4]

lemma pert5 {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) {m : ℝ} (hm : 0 < m)
    (hz : ∀ i, |z i| ≤ m)
    (ht : 0 ≤ L5 P z) : -(3*5*m/10000) ≤ L5 sample z := by
  have z0 : |(0:ℝ)| ≤ m := by rw [abs_zero];exact hm.le
  have zn (i) : |-z i| ≤ m := by rw [abs_neg];exact hz i
  have h0 := row_error h 0 1 2 n012 z0 z0 z0
  have h1 := row_error h 2 3 6 n236 (hz 7) (zn 4) z0
  have h2 := row_error h 4 6 0 n460 z0 z0 (hz 8)
  have h3 := row_error h 5 0 1 n501 z0 (hz 0) z0
  have h4 := row_error h 5 2 3 n523 z0 (hz 6) (zn 3)
  unfold L5 at ht ⊢
  linarith only [ht,h0,h1,h2,h3,h4]

lemma pert6 {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) {m : ℝ} (hm : 0 < m)
    (hz : ∀ i, |z i| ≤ m)
    (ht : 0 ≤ L6 P z) : -(3*5*m/10000) ≤ L6 sample z := by
  have z0 : |(0:ℝ)| ≤ m := by rw [abs_zero];exact hm.le
  have zn (i) : |-z i| ≤ m := by rw [abs_neg];exact hz i
  have h0 := row_error h 0 1 2 n012 z0 z0 z0
  have h1 := row_error h 2 3 6 n236 (hz 7) (zn 4) z0
  have h2 := row_error h 4 0 3 n403 z0 (hz 5) z0
  have h3 := row_error h 5 2 1 n521 z0 (hz 0) (zn 3)
  have h4 := row_error h 5 6 0 n560 z0 z0 (hz 9)
  unfold L6 at ht ⊢
  linarith only [ht,h0,h1,h2,h3,h4]

lemma pert7 {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) {m : ℝ} (hm : 0 < m)
    (hz : ∀ i, |z i| ≤ m)
    (ht : 0 ≤ L7 P z) : -(3*5*m/10000) ≤ L7 sample z := by
  have z0 : |(0:ℝ)| ≤ m := by rw [abs_zero];exact hm.le
  have zn (i) : |-z i| ≤ m := by rw [abs_neg];exact hz i
  have h0 := row_error h 0 2 3 n023 z0 z0 z0
  have h1 := row_error h 2 3 6 n236 (hz 7) (zn 4) z0
  have h2 := row_error h 4 0 2 n402 z0 (hz 2) z0
  have h3 := row_error h 5 1 0 n510 z0 z0 (zn 0)
  have h4 := row_error h 5 6 1 n561 (zn 1) (hz 0) (hz 9)
  unfold L7 at ht ⊢
  linarith only [ht,h0,h1,h2,h3,h4]

lemma pert8 {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) {m : ℝ} (hm : 0 < m)
    (hz : ∀ i, |z i| ≤ m)
    (ht : 0 ≤ L8 P z) : -(3*5*m/10000) ≤ L8 sample z := by
  have z0 : |(0:ℝ)| ≤ m := by rw [abs_zero];exact hm.le
  have zn (i) : |-z i| ≤ m := by rw [abs_neg];exact hz i
  have h0 := row_error h 0 3 6 n036 (hz 7) z0 z0
  have h1 := row_error h 2 0 3 n203 z0 z0 z0
  have h2 := row_error h 4 6 2 n462 (zn 4) (hz 2) (hz 8)
  have h3 := row_error h 5 1 0 n510 z0 z0 (zn 0)
  have h4 := row_error h 5 2 1 n521 z0 (hz 0) (zn 3)
  unfold L8 at ht ⊢
  linarith only [ht,h0,h1,h2,h3,h4]

lemma pert9 {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) {m : ℝ} (hm : 0 < m)
    (hz : ∀ i, |z i| ≤ m)
    (ht : 0 ≤ L9 P z) : -(3*5*m/10000) ≤ L9 sample z := by
  have z0 : |(0:ℝ)| ≤ m := by rw [abs_zero];exact hm.le
  have zn (i) : |-z i| ≤ m := by rw [abs_neg];exact hz i
  have h0 := row_error h 0 2 3 n023 z0 z0 z0
  have h1 := row_error h 2 3 0 n230 z0 z0 z0
  have h2 := row_error h 4 0 6 n406 z0 (zn 8) z0
  have h3 := row_error h 5 1 2 n512 z0 (hz 3) (zn 0)
  have h4 := row_error h 5 6 1 n561 (zn 1) (hz 0) (hz 9)
  unfold L9 at ht ⊢
  linarith only [ht,h0,h1,h2,h3,h4]

lemma rigid {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) (hs : system P z) : z = 0 := by
  obtain ⟨q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10⟩ := hs
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => |z j|) Finset.univ_nonempty
  let m := |z i|
  have hz (j) : |z j| ≤ m := hi j (Finset.mem_univ _)
  rcases (abs_nonneg (z i)).eq_or_lt with hm | hm
  · funext j
    exact abs_nonpos_iff.mp ((hz j).trans hm.ge)
  have hM : 0 < m := hm
  have h0 := pert0 h z hM hz q0
  norm_num [L0,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x] at h0
  have h1 := pert1 h z hM hz q1
  norm_num [L1,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x] at h1
  have h2 := pert2 h z hM hz q2
  norm_num [L2,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x] at h2
  have h3 := pert3 h z hM hz q3
  norm_num [L3,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x] at h3
  have h4 := pert4 h z hM hz q4
  norm_num [L4,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x] at h4
  have h5 := pert5 h z hM hz q5
  norm_num [L5,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x] at h5
  have h6 := pert6 h z hM hz q6
  norm_num [L6,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x] at h6
  have h7 := pert7 h z hM hz q7
  norm_num [L7,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x] at h7
  have h8 := pert8 h z hM hz q8
  norm_num [L8,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x] at h8
  have h9 := pert9 h z hM hz q9
  norm_num [L9,det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x] at h9
  norm_num [L10] at q10
  ring_nf at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hsmall : ∀ j, |z j| < m := by
    intro j
    fin_cases j
    · change |z 0| < m
      rw [abs_lt]
      constructor <;> linarith only [hM,q10,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
    · change |z 1| < m
      rw [abs_lt]
      constructor <;> linarith only [hM,q10,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
    · change |z 2| < m
      rw [abs_lt]
      constructor <;> linarith only [hM,q10,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
    · change |z 3| < m
      rw [abs_lt]
      constructor <;> linarith only [hM,q10,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
    · change |z 4| < m
      rw [abs_lt]
      constructor <;> linarith only [hM,q10,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
    · change |z 5| < m
      rw [abs_lt]
      constructor <;> linarith only [hM,q10,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
    · change |z 6| < m
      rw [abs_lt]
      constructor <;> linarith only [hM,q10,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
    · change |z 7| < m
      rw [abs_lt]
      constructor <;> linarith only [hM,q10,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
    · change |z 8| < m
      rw [abs_lt]
      constructor <;> linarith only [hM,q10,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
    · change |z 9| < m
      rw [abs_lt]
      constructor <;> linarith only [hM,q10,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  exact (lt_irrefl m (hsmall i)).elim

end PentMix.Table.Local.P5
