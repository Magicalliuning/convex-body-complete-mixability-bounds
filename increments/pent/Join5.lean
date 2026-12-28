import Nodes5
noncomputable section
open Set Filter Topology
namespace PentMix.Table.Local.P5

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def vector (p : Verts) (F : E → E → ℝ) : Fin 10 → ℝ :=
  ![F (nodes p 1) (nodes p 5),
    F (nodes p 1) (nodes p 6),
    F (nodes p 2) (nodes p 4),
    F (nodes p 2) (nodes p 5),
    F (nodes p 2) (nodes p 6),
    F (nodes p 3) (nodes p 4),
    F (nodes p 3) (nodes p 5),
    F (nodes p 3) (nodes p 6),
    F (nodes p 4) (nodes p 6),
    F (nodes p 5) (nodes p 6)]

def proper (P : Nodes) : Prop :=
  det (P 0) (P 1) (P 2) ≠ 0 ∧
  det (P 2) (P 3) (P 0) ≠ 0 ∧
  det (P 4) (P 2) (P 6) ≠ 0 ∧
  det (P 5) (P 0) (P 1) ≠ 0 ∧
  det (P 5) (P 6) (P 3) ≠ 0 ∧
  det (P 0) (P 3) (P 6) ≠ 0 ∧
  det (P 2) (P 6) (P 1) ≠ 0 ∧
  det (P 4) (P 0) (P 2) ≠ 0 ∧
  det (P 5) (P 1) (P 0) ≠ 0 ∧
  det (P 5) (P 2) (P 3) ≠ 0 ∧
  det (P 2) (P 1) (P 0) ≠ 0 ∧
  det (P 4) (P 2) (P 3) ≠ 0 ∧
  det (P 5) (P 0) (P 2) ≠ 0 ∧
  det (P 5) (P 6) (P 1) ≠ 0 ∧
  det (P 0) (P 1) (P 6) ≠ 0 ∧
  det (P 5) (P 6) (P 2) ≠ 0 ∧
  det (P 4) (P 0) (P 3) ≠ 0 ∧
  det (P 5) (P 2) (P 1) ≠ 0 ∧
  det (P 2) (P 3) (P 6) ≠ 0 ∧
  det (P 4) (P 6) (P 0) ≠ 0 ∧
  det (P 5) (P 6) (P 0) ≠ 0 ∧
  det (P 0) (P 2) (P 3) ≠ 0 ∧
  det (P 2) (P 0) (P 3) ≠ 0 ∧
  det (P 4) (P 6) (P 2) ≠ 0 ∧
  det (P 4) (P 0) (P 6) ≠ 0 ∧
  det (P 5) (P 1) (P 2) ≠ 0

lemma good : ∀ᶠ P in 𝓝 sample, proper P := by
  have ht (i j k : Fin 8) (h : det (sample i) (sample j) (sample k) ≠ 0) :=
    det_away sample (continuous_apply i).continuousAt (continuous_apply j).continuousAt
      (continuous_apply k).continuousAt h
  unfold proper
  apply Filter.Eventually.and
  · exact ht 0 1 2 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 2 3 0 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 4 2 6 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 5 0 1 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 5 6 3 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 0 3 6 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 2 6 1 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 4 0 2 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 5 1 0 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 5 2 3 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 2 1 0 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 4 2 3 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 5 0 2 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 5 6 1 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 0 1 6 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 5 6 2 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 4 0 3 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 5 2 1 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 2 3 6 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 4 6 0 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 5 6 0 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 0 2 3 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 2 0 3 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 4 6 2 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 4 0 6 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  exact ht 5 1 2 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])

lemma impose (p : Verts) (hm : ∀ i, nodes p i ∈ region p) (hp : proper (nodes p))
    (F : E → E → ℝ) (hf : pinned (nodes p 0) (nodes p 1) (nodes p 2) (nodes p 2) (nodes p 3) F)
    (hv : Valid (region p) 5 F) (hb : boundary F (p 0) (p 1) (p 2) (p 3) (p 4) ≤ 0) :
    system (nodes p) (vector p F) := by
  obtain ⟨rev,basezero,g0,g1⟩ := hf
  obtain ⟨d012,d230,d426,d501,d563,d036,d261,d402,d510,d523,d210,d423,d502,d561,d016,d562,d403,d521,d236,d460,d560,d023,d203,d462,d406,d512⟩ := hp
  have e01 : F (nodes p 0) (nodes p 1) = 0 := basezero _
  have e12 : F (nodes p 1) (nodes p 2) = 0 := g0
  have e20 : F (nodes p 2) (nodes p 0) = 0 := by rw [rev,basezero,neg_zero]
  have e23 : F (nodes p 2) (nodes p 3) = 0 := g1
  have e30 : F (nodes p 3) (nodes p 0) = 0 := by rw [rev,basezero,neg_zero]
  have e02 : F (nodes p 0) (nodes p 2) = 0 := basezero _
  have e42 : F (nodes p 4) (nodes p 2) = (-vector p F 2) := rev _ _
  have e26 : F (nodes p 2) (nodes p 6) = vector p F 4 := rfl
  have e64 : F (nodes p 6) (nodes p 4) = (-vector p F 8) := rev _ _
  have e50 : F (nodes p 5) (nodes p 0) = 0 := by rw [rev,basezero,neg_zero]
  have e15 : F (nodes p 1) (nodes p 5) = vector p F 0 := rfl
  have e56 : F (nodes p 5) (nodes p 6) = vector p F 9 := rfl
  have e63 : F (nodes p 6) (nodes p 3) = (-vector p F 7) := rev _ _
  have e35 : F (nodes p 3) (nodes p 5) = vector p F 6 := rfl
  have e03 : F (nodes p 0) (nodes p 3) = 0 := basezero _
  have e36 : F (nodes p 3) (nodes p 6) = vector p F 7 := rfl
  have e60 : F (nodes p 6) (nodes p 0) = 0 := by rw [rev,basezero,neg_zero]
  have e61 : F (nodes p 6) (nodes p 1) = (-vector p F 1) := rev _ _
  have e40 : F (nodes p 4) (nodes p 0) = 0 := by rw [rev,basezero,neg_zero]
  have e24 : F (nodes p 2) (nodes p 4) = vector p F 2 := rfl
  have e51 : F (nodes p 5) (nodes p 1) = (-vector p F 0) := rev _ _
  have e10 : F (nodes p 1) (nodes p 0) = 0 := by rw [rev,basezero,neg_zero]
  have e05 : F (nodes p 0) (nodes p 5) = 0 := basezero _
  have e52 : F (nodes p 5) (nodes p 2) = (-vector p F 3) := rev _ _
  have e21 : F (nodes p 2) (nodes p 1) = 0 := by rw [rev,g0,neg_zero]
  have e34 : F (nodes p 3) (nodes p 4) = vector p F 5 := rfl
  have e25 : F (nodes p 2) (nodes p 5) = vector p F 3 := rfl
  have e16 : F (nodes p 1) (nodes p 6) = vector p F 1 := rfl
  have e62 : F (nodes p 6) (nodes p 2) = (-vector p F 4) := rev _ _
  have e46 : F (nodes p 4) (nodes p 6) = vector p F 8 := rfl
  have e04 : F (nodes p 0) (nodes p 4) = 0 := basezero _
  have e32 : F (nodes p 3) (nodes p 2) = 0 := by rw [rev,g1,neg_zero]
  have e06 : F (nodes p 0) (nodes p 6) = 0 := basezero _
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h := hv _ _ _ (col02455 p hm) (col13206 p hm) (col20613 p hm) (by
      intro i
      fin_cases i
      · exact d012
      · exact d230
      · exact d426
      · exact d501
      · exact d563)
    rw [cost,Fin.sum_univ_five] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 1) (nodes p 2) +
      ratio F (nodes p 2) (nodes p 3) (nodes p 0) +
      ratio F (nodes p 4) (nodes p 2) (nodes p 6) +
      ratio F (nodes p 5) (nodes p 0) (nodes p 1) +
      ratio F (nodes p 5) (nodes p 6) (nodes p 3) at h
    unfold ratio at h
    rw [e01,e12,e20,e23,e30,e02,e42,e26,e64,e50,e15,e56,e63,e35] at h
    exact h
  · have h := hv _ _ _ (col02455 p hm) (col36012 p hm) (col61203 p hm) (by
      intro i
      fin_cases i
      · exact d036
      · exact d261
      · exact d402
      · exact d510
      · exact d523)
    rw [cost,Fin.sum_univ_five] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 3) (nodes p 6) +
      ratio F (nodes p 2) (nodes p 6) (nodes p 1) +
      ratio F (nodes p 4) (nodes p 0) (nodes p 2) +
      ratio F (nodes p 5) (nodes p 1) (nodes p 0) +
      ratio F (nodes p 5) (nodes p 2) (nodes p 3) at h
    unfold ratio at h
    rw [e03,e36,e60,e26,e61,e12,e40,e02,e24,e51,e10,e05,e52,e23,e35] at h
    exact h
  · have h := hv _ _ _ (col02455 p hm) (col31206 p hm) (col60321 p hm) (by
      intro i
      fin_cases i
      · exact d036
      · exact d210
      · exact d423
      · exact d502
      · exact d561)
    rw [cost,Fin.sum_univ_five] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 3) (nodes p 6) +
      ratio F (nodes p 2) (nodes p 1) (nodes p 0) +
      ratio F (nodes p 4) (nodes p 2) (nodes p 3) +
      ratio F (nodes p 5) (nodes p 0) (nodes p 2) +
      ratio F (nodes p 5) (nodes p 6) (nodes p 1) at h
    unfold ratio at h
    rw [e03,e36,e60,e21,e10,e02,e42,e23,e34,e50,e25,e56,e61,e15] at h
    exact h
  · have h := hv _ _ _ (col02455 p hm) (col13206 p hm) (col60312 p hm) (by
      intro i
      fin_cases i
      · exact d016
      · exact d230
      · exact d423
      · exact d501
      · exact d562)
    rw [cost,Fin.sum_univ_five] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 1) (nodes p 6) +
      ratio F (nodes p 2) (nodes p 3) (nodes p 0) +
      ratio F (nodes p 4) (nodes p 2) (nodes p 3) +
      ratio F (nodes p 5) (nodes p 0) (nodes p 1) +
      ratio F (nodes p 5) (nodes p 6) (nodes p 2) at h
    unfold ratio at h
    rw [e01,e16,e60,e23,e30,e02,e42,e34,e50,e15,e56,e62,e25] at h
    exact h
  · have h := hv _ _ _ (col02455 p hm) (col31026 p hm) (col60312 p hm) (by
      intro i
      fin_cases i
      · exact d036
      · exact d210
      · exact d403
      · exact d521
      · exact d562)
    rw [cost,Fin.sum_univ_five] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 3) (nodes p 6) +
      ratio F (nodes p 2) (nodes p 1) (nodes p 0) +
      ratio F (nodes p 4) (nodes p 0) (nodes p 3) +
      ratio F (nodes p 5) (nodes p 2) (nodes p 1) +
      ratio F (nodes p 5) (nodes p 6) (nodes p 2) at h
    unfold ratio at h
    rw [e03,e36,e60,e21,e10,e02,e40,e34,e52,e15,e56,e62,e25] at h
    exact h
  · have h := hv _ _ _ (col02455 p hm) (col13602 p hm) (col26013 p hm) (by
      intro i
      fin_cases i
      · exact d012
      · exact d236
      · exact d460
      · exact d501
      · exact d523)
    rw [cost,Fin.sum_univ_five] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 1) (nodes p 2) +
      ratio F (nodes p 2) (nodes p 3) (nodes p 6) +
      ratio F (nodes p 4) (nodes p 6) (nodes p 0) +
      ratio F (nodes p 5) (nodes p 0) (nodes p 1) +
      ratio F (nodes p 5) (nodes p 2) (nodes p 3) at h
    unfold ratio at h
    rw [e01,e12,e20,e23,e36,e62,e46,e60,e04,e50,e15,e52,e35] at h
    exact h
  · have h := hv _ _ _ (col02455 p hm) (col13026 p hm) (col26310 p hm) (by
      intro i
      fin_cases i
      · exact d012
      · exact d236
      · exact d403
      · exact d521
      · exact d560)
    rw [cost,Fin.sum_univ_five] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 1) (nodes p 2) +
      ratio F (nodes p 2) (nodes p 3) (nodes p 6) +
      ratio F (nodes p 4) (nodes p 0) (nodes p 3) +
      ratio F (nodes p 5) (nodes p 2) (nodes p 1) +
      ratio F (nodes p 5) (nodes p 6) (nodes p 0) at h
    unfold ratio at h
    rw [e01,e12,e20,e23,e36,e62,e40,e03,e34,e52,e21,e15,e56,e60,e05] at h
    exact h
  · have h := hv _ _ _ (col02455 p hm) (col23016 p hm) (col36201 p hm) (by
      intro i
      fin_cases i
      · exact d023
      · exact d236
      · exact d402
      · exact d510
      · exact d561)
    rw [cost,Fin.sum_univ_five] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 2) (nodes p 3) +
      ratio F (nodes p 2) (nodes p 3) (nodes p 6) +
      ratio F (nodes p 4) (nodes p 0) (nodes p 2) +
      ratio F (nodes p 5) (nodes p 1) (nodes p 0) +
      ratio F (nodes p 5) (nodes p 6) (nodes p 1) at h
    unfold ratio at h
    rw [e02,e23,e30,e36,e62,e40,e24,e51,e10,e05,e56,e61,e15] at h
    exact h
  · have h := hv _ _ _ (col02455 p hm) (col30612 p hm) (col63201 p hm) (by
      intro i
      fin_cases i
      · exact d036
      · exact d203
      · exact d462
      · exact d510
      · exact d521)
    rw [cost,Fin.sum_univ_five] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 3) (nodes p 6) +
      ratio F (nodes p 2) (nodes p 0) (nodes p 3) +
      ratio F (nodes p 4) (nodes p 6) (nodes p 2) +
      ratio F (nodes p 5) (nodes p 1) (nodes p 0) +
      ratio F (nodes p 5) (nodes p 2) (nodes p 1) at h
    unfold ratio at h
    rw [e03,e36,e60,e20,e32,e46,e62,e24,e51,e10,e05,e52,e21,e15] at h
    exact h
  · have h := hv _ _ _ (col02455 p hm) (col23016 p hm) (col30621 p hm) (by
      intro i
      fin_cases i
      · exact d023
      · exact d230
      · exact d406
      · exact d512
      · exact d561)
    rw [cost,Fin.sum_univ_five] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 2) (nodes p 3) +
      ratio F (nodes p 2) (nodes p 3) (nodes p 0) +
      ratio F (nodes p 4) (nodes p 0) (nodes p 6) +
      ratio F (nodes p 5) (nodes p 1) (nodes p 2) +
      ratio F (nodes p 5) (nodes p 6) (nodes p 1) at h
    unfold ratio at h
    rw [e02,e23,e30,e40,e06,e64,e51,e12,e25,e56,e61,e15] at h
    exact h
  · change boundary F (nodes p 0) (nodes p 1) (nodes p 2) (nodes p 3) (nodes p 4) ≤ 0 at hb
    rw [boundary,e01,e12,e23,e34,e40] at hb
    exact neg_nonneg.mpr hb

lemma local_result : ∀ᶠ p in 𝓝 point, Mix (region p) 5 := by
  have hc := center_cont
  have hd := continuous
  unfold ContinuousAt at hd
  rw [base] at hd
  have h0 (i j l : Fin 8) (hv : det (sample i) (sample j) (sample l) ≠ 0) :=
    det_away point (node_cont i) (node_cont j) (node_cont l) (by rwa [base])
  have hx0 := h0 0 1 2 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  have hx1 := h0 0 2 3 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  have ht : ∀ᶠ p in 𝓝 point, det (centroid (region p))
      (pivot (centroid (region p)) (nodes p 0) (nodes p 1) (nodes p 2))
      (pivot (centroid (region p)) (nodes p 0) (nodes p 2) (nodes p 3)) ≠ 0 := by
    refine det_away point hc (u:=fun p => centroid (region p))
      (v:=fun p => (pivot (centroid (region p)) (nodes p 0) (nodes p 1) (nodes p 2))) (w:=fun p => (pivot (centroid (region p)) (nodes p 0) (nodes p 2) (nodes p 3))) ?_ ?_ ?_
    · exact ((((node_cont 0).add (node_cont 1)).add (node_cont 2)).sub hc).sub hc
    · exact ((((node_cont 0).add (node_cont 2)).add (node_cont 3)).sub hc).sub hc
    rw [centroid_point,base]
    norm_num [det,pivot,fixedG,PiLp.add_apply,PiLp.sub_apply,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply]
  filter_upwards [near_positive,regs,hd.eventually good,hd.eventually (stable.near strict),
    hx0,hx1,ht] with p hpos hm hp hstrict h1 h2 hn
  apply mix_pinned hpos.isPentagon hpos.cycle h1 h2 hn
  intro F hf hv
  by_contra! hneg
  have hz := hstrict _ (impose p hm hp F hf hv hneg.le)
  obtain ⟨rev,basezero,g0,g1⟩ := hf
  change boundary F (nodes p 0) (nodes p 1) (nodes p 2) (nodes p 3) (nodes p 4) < 0 at hneg
  have b34 : F (nodes p 3) (nodes p 4) = 0 := congrFun hz 5
  unfold boundary at hneg
  have t0 : F (nodes p 0) (nodes p 1) = 0 := basezero _
  have t1 : F (nodes p 1) (nodes p 2) = 0 := g0
  have t2 : F (nodes p 2) (nodes p 3) = 0 := g1
  have t3 : F (nodes p 3) (nodes p 4) = 0 := b34
  have t4 : F (nodes p 4) (nodes p 0) = 0 := by rw [rev,basezero,neg_zero]
  linarith only [hneg,t0,t1,t2,t3,t4]

end PentMix.Table.Local.P5

