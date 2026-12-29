import ExplicitCore
noncomputable section
open Set Filter Topology
namespace PentMix.Table.Local.P4

set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

lemma n046 : 1/3 ≤ |det (sample 0) (sample 4) (sample 6)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n213 : 1/3 ≤ |det (sample 2) (sample 1) (sample 3)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n534 : 1/3 ≤ |det (sample 5) (sample 3) (sample 4)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n561 : 1/3 ≤ |det (sample 5) (sample 6) (sample 1)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n531 : 1/3 ≤ |det (sample 5) (sample 3) (sample 1)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n564 : 1/3 ≤ |det (sample 5) (sample 6) (sample 4)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n013 : 1/3 ≤ |det (sample 0) (sample 1) (sample 3)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n231 : 1/3 ≤ |det (sample 2) (sample 3) (sample 1)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n546 : 1/3 ≤ |det (sample 5) (sample 4) (sample 6)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n034 : 1/3 ≤ |det (sample 0) (sample 3) (sample 4)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n246 : 1/3 ≤ |det (sample 2) (sample 4) (sample 6)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n513 : 1/3 ≤ |det (sample 5) (sample 1) (sample 3)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n014 : 1/3 ≤ |det (sample 0) (sample 1) (sample 4)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n563 : 1/3 ≤ |det (sample 5) (sample 6) (sample 3)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n016 : 1/3 ≤ |det (sample 0) (sample 1) (sample 6)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n243 : 1/3 ≤ |det (sample 2) (sample 4) (sample 3)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n036 : 1/3 ≤ |det (sample 0) (sample 3) (sample 6)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n241 : 1/3 ≤ |det (sample 2) (sample 4) (sample 1)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n261 : 1/3 ≤ |det (sample 2) (sample 6) (sample 1)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n264 : 1/3 ≤ |det (sample 2) (sample 6) (sample 4)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n543 : 1/3 ≤ |det (sample 5) (sample 4) (sample 3)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n134 : 1/3 ≤ |det (sample 1) (sample 3) (sample 4)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n316 : 1/3 ≤ |det (sample 3) (sample 1) (sample 6)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n461 : 1/3 ≤ |det (sample 4) (sample 6) (sample 1)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
lemma n643 : 1/3 ≤ |det (sample 6) (sample 4) (sample 3)| := by
  norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]

lemma regular {P : Nodes} (h : Close P sample) : proper P := by
  exact ⟨close_ne h 0 4 6 n046,
    close_ne h 2 1 3 n213,
    close_ne h 5 3 4 n534,
    close_ne h 5 6 1 n561,
    close_ne h 5 3 1 n531,
    close_ne h 5 6 4 n564,
    close_ne h 0 1 3 n013,
    close_ne h 2 3 1 n231,
    close_ne h 5 4 6 n546,
    close_ne h 0 3 4 n034,
    close_ne h 2 4 6 n246,
    close_ne h 5 1 3 n513,
    close_ne h 0 1 4 n014,
    close_ne h 5 6 3 n563,
    close_ne h 0 1 6 n016,
    close_ne h 2 4 3 n243,
    close_ne h 0 3 6 n036,
    close_ne h 2 4 1 n241,
    close_ne h 2 6 1 n261,
    close_ne h 2 6 4 n264,
    close_ne h 5 4 3 n543,
    close_ne h 1 3 4 n134,
    close_ne h 3 1 6 n316,
    close_ne h 4 6 1 n461,
    close_ne h 6 4 3 n643⟩

lemma pert0 {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) {m : ℝ} (hm : 0 < m)
    (hz : ∀ i, |z i| ≤ m)
    (ht : 0 ≤ L0 P z) : -(3*4*m/10000) ≤ L0 sample z := by
  have z0 : |(0:ℝ)| ≤ m := by rw [abs_zero];exact hm.le
  have zn (i) : |-z i| ≤ m := by rw [abs_neg];exact hz i
  have h0 := row_error h 0 4 6 n046 (hz 8) (zn 0) (hz 1)
  have h1 := row_error h 2 1 3 n213 z0 z0 z0
  have h2 := row_error h 5 3 4 n534 (hz 4) (hz 7) (zn 5)
  have h3 := row_error h 5 6 1 n561 z0 z0 (hz 9)
  unfold L0 at ht ⊢
  linarith only [ht,h0,h1,h2,h3]

lemma pert1 {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) {m : ℝ} (hm : 0 < m)
    (hz : ∀ i, |z i| ≤ m)
    (ht : 0 ≤ L1 P z) : -(3*4*m/10000) ≤ L1 sample z := by
  have z0 : |(0:ℝ)| ≤ m := by rw [abs_zero];exact hm.le
  have zn (i) : |-z i| ≤ m := by rw [abs_neg];exact hz i
  have h0 := row_error h 0 4 6 n046 (hz 8) (zn 0) (hz 1)
  have h1 := row_error h 2 1 3 n213 z0 z0 z0
  have h2 := row_error h 5 3 1 n531 z0 z0 (zn 5)
  have h3 := row_error h 5 6 4 n564 (zn 8) (hz 7) (hz 9)
  unfold L1 at ht ⊢
  linarith only [ht,h0,h1,h2,h3]

lemma pert2 {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) {m : ℝ} (hm : 0 < m)
    (hz : ∀ i, |z i| ≤ m)
    (ht : 0 ≤ L2 P z) : -(3*4*m/10000) ≤ L2 sample z := by
  have z0 : |(0:ℝ)| ≤ m := by rw [abs_zero];exact hm.le
  have zn (i) : |-z i| ≤ m := by rw [abs_neg];exact hz i
  have h0 := row_error h 0 1 3 n013 z0 z0 z0
  have h1 := row_error h 2 3 1 n231 z0 z0 z0
  have h2 := row_error h 5 4 6 n546 (hz 8) (zn 9) (zn 7)
  have h3 := row_error h 5 6 4 n564 (zn 8) (hz 7) (hz 9)
  unfold L2 at ht ⊢
  linarith only [ht,h0,h1,h2,h3]

lemma pert3 {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) {m : ℝ} (hm : 0 < m)
    (hz : ∀ i, |z i| ≤ m)
    (ht : 0 ≤ L3 P z) : -(3*4*m/10000) ≤ L3 sample z := by
  have z0 : |(0:ℝ)| ≤ m := by rw [abs_zero];exact hm.le
  have zn (i) : |-z i| ≤ m := by rw [abs_neg];exact hz i
  have h0 := row_error h 0 3 4 n034 (hz 4) (zn 1) z0
  have h1 := row_error h 2 4 6 n246 (hz 8) (zn 3) (hz 2)
  have h2 := row_error h 5 1 3 n513 z0 (hz 5) z0
  have h3 := row_error h 5 6 1 n561 z0 z0 (hz 9)
  unfold L3 at ht ⊢
  linarith only [ht,h0,h1,h2,h3]

lemma pert4 {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) {m : ℝ} (hm : 0 < m)
    (hz : ∀ i, |z i| ≤ m)
    (ht : 0 ≤ L4 P z) : -(3*4*m/10000) ≤ L4 sample z := by
  have z0 : |(0:ℝ)| ≤ m := by rw [abs_zero];exact hm.le
  have zn (i) : |-z i| ≤ m := by rw [abs_neg];exact hz i
  have h0 := row_error h 0 1 4 n014 z0 (zn 1) z0
  have h1 := row_error h 2 4 6 n246 (hz 8) (zn 3) (hz 2)
  have h2 := row_error h 5 3 1 n531 z0 z0 (zn 5)
  have h3 := row_error h 5 6 3 n563 (zn 6) (hz 5) (hz 9)
  unfold L4 at ht ⊢
  linarith only [ht,h0,h1,h2,h3]

lemma pert5 {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) {m : ℝ} (hm : 0 < m)
    (hz : ∀ i, |z i| ≤ m)
    (ht : 0 ≤ L5 P z) : -(3*4*m/10000) ≤ L5 sample z := by
  have z0 : |(0:ℝ)| ≤ m := by rw [abs_zero];exact hm.le
  have zn (i) : |-z i| ≤ m := by rw [abs_neg];exact hz i
  have h0 := row_error h 0 1 6 n016 z0 (zn 0) z0
  have h1 := row_error h 2 4 3 n243 (zn 4) z0 (hz 2)
  have h2 := row_error h 5 3 1 n531 z0 z0 (zn 5)
  have h3 := row_error h 5 6 4 n564 (zn 8) (hz 7) (hz 9)
  unfold L5 at ht ⊢
  linarith only [ht,h0,h1,h2,h3]

lemma pert6 {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) {m : ℝ} (hm : 0 < m)
    (hz : ∀ i, |z i| ≤ m)
    (ht : 0 ≤ L6 P z) : -(3*4*m/10000) ≤ L6 sample z := by
  have z0 : |(0:ℝ)| ≤ m := by rw [abs_zero];exact hm.le
  have zn (i) : |-z i| ≤ m := by rw [abs_neg];exact hz i
  have h0 := row_error h 0 3 6 n036 (hz 6) (zn 0) z0
  have h1 := row_error h 2 4 1 n241 z0 z0 (hz 2)
  have h2 := row_error h 5 1 3 n513 z0 (hz 5) z0
  have h3 := row_error h 5 6 4 n564 (zn 8) (hz 7) (hz 9)
  unfold L6 at ht ⊢
  linarith only [ht,h0,h1,h2,h3]

lemma pert7 {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) {m : ℝ} (hm : 0 < m)
    (hz : ∀ i, |z i| ≤ m)
    (ht : 0 ≤ L7 P z) : -(3*4*m/10000) ≤ L7 sample z := by
  have z0 : |(0:ℝ)| ≤ m := by rw [abs_zero];exact hm.le
  have zn (i) : |-z i| ≤ m := by rw [abs_neg];exact hz i
  have h0 := row_error h 0 1 3 n013 z0 z0 z0
  have h1 := row_error h 2 6 1 n261 z0 z0 (hz 3)
  have h2 := row_error h 5 3 4 n534 (hz 4) (hz 7) (zn 5)
  have h3 := row_error h 5 4 6 n546 (hz 8) (zn 9) (zn 7)
  unfold L7 at ht ⊢
  linarith only [ht,h0,h1,h2,h3]

lemma pert8 {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) {m : ℝ} (hm : 0 < m)
    (hz : ∀ i, |z i| ≤ m)
    (ht : 0 ≤ L8 P z) : -(3*4*m/10000) ≤ L8 sample z := by
  have z0 : |(0:ℝ)| ≤ m := by rw [abs_zero];exact hm.le
  have zn (i) : |-z i| ≤ m := by rw [abs_neg];exact hz i
  have h0 := row_error h 0 1 6 n016 z0 (zn 0) z0
  have h1 := row_error h 2 6 4 n264 (zn 8) (zn 2) (hz 3)
  have h2 := row_error h 5 3 1 n531 z0 z0 (zn 5)
  have h3 := row_error h 5 4 3 n543 (zn 4) (hz 5) (zn 7)
  unfold L8 at ht ⊢
  linarith only [ht,h0,h1,h2,h3]

lemma pert9 {P : Nodes} (h : Close P sample) (z : Fin 10 → ℝ) {m : ℝ} (hm : 0 < m)
    (hz : ∀ i, |z i| ≤ m)
    (ht : 0 ≤ L9 P z) : -(3*4*m/10000) ≤ L9 sample z := by
  have z0 : |(0:ℝ)| ≤ m := by rw [abs_zero];exact hm.le
  have zn (i) : |-z i| ≤ m := by rw [abs_neg];exact hz i
  have h0 := row_error h 1 3 4 n134 (hz 4) z0 z0
  have h1 := row_error h 3 1 6 n316 z0 (zn 6) z0
  have h2 := row_error h 4 6 1 n461 z0 z0 (hz 8)
  have h3 := row_error h 6 4 3 n643 (zn 4) (hz 6) (zn 8)
  unfold L9 at ht ⊢
  linarith only [ht,h0,h1,h2,h3]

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

end PentMix.Table.Local.P4
