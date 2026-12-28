import Nodes3
noncomputable section
open Set Filter Topology
namespace PentMix.Table.Local.P3

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def vector (p : Verts) (F : E → E → ℝ) : Fin 13 → ℝ :=
  ![F (nodes p 0) (nodes p 6),
    F (nodes p 0) (nodes p 7),
    F (nodes p 0) (nodes p 4),
    F (nodes p 2) (nodes p 4),
    F (nodes p 2) (nodes p 6),
    F (nodes p 2) (nodes p 7),
    F (nodes p 3) (nodes p 4),
    F (nodes p 3) (nodes p 5),
    F (nodes p 3) (nodes p 6),
    F (nodes p 3) (nodes p 7),
    F (nodes p 4) (nodes p 5),
    F (nodes p 4) (nodes p 6),
    F (nodes p 5) (nodes p 6)]

def proper (P : Nodes) : Prop :=
  det (P 0) (P 1) (P 6) ≠ 0 ∧
  det (P 2) (P 6) (P 3) ≠ 0 ∧
  det (P 5) (P 3) (P 1) ≠ 0 ∧
  det (P 0) (P 3) (P 6) ≠ 0 ∧
  det (P 2) (P 1) (P 3) ≠ 0 ∧
  det (P 5) (P 6) (P 1) ≠ 0 ∧
  det (P 0) (P 1) (P 3) ≠ 0 ∧
  det (P 2) (P 6) (P 1) ≠ 0 ∧
  det (P 5) (P 3) (P 6) ≠ 0 ∧
  det (P 2) (P 3) (P 6) ≠ 0 ∧
  det (P 2) (P 3) (P 1) ≠ 0 ∧
  det (P 5) (P 6) (P 3) ≠ 0 ∧
  det (P 0) (P 6) (P 1) ≠ 0 ∧
  det (P 2) (P 3) (P 7) ≠ 0 ∧
  det (P 5) (P 1) (P 4) ≠ 0 ∧
  det (P 0) (P 1) (P 7) ≠ 0 ∧
  det (P 5) (P 3) (P 4) ≠ 0 ∧
  det (P 0) (P 3) (P 7) ≠ 0 ∧
  det (P 2) (P 1) (P 4) ≠ 0 ∧
  det (P 0) (P 3) (P 4) ≠ 0 ∧
  det (P 2) (P 1) (P 7) ≠ 0 ∧
  det (P 2) (P 3) (P 4) ≠ 0 ∧
  det (P 0) (P 1) (P 4) ≠ 0 ∧
  det (P 5) (P 6) (P 4) ≠ 0 ∧
  det (P 0) (P 6) (P 4) ≠ 0

lemma good : ∀ᶠ P in 𝓝 sample, proper P := by
  have ht (i j k : Fin 8) (h : det (sample i) (sample j) (sample k) ≠ 0) :=
    det_away sample (continuous_apply i).continuousAt (continuous_apply j).continuousAt
      (continuous_apply k).continuousAt h
  unfold proper
  apply Filter.Eventually.and
  · exact ht 0 1 6 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 2 6 3 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 5 3 1 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 0 3 6 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 2 1 3 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 5 6 1 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 0 1 3 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 2 6 1 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 5 3 6 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 2 3 6 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 2 3 1 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 5 6 3 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 0 6 1 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 2 3 7 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 5 1 4 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 0 1 7 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 5 3 4 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 0 3 7 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 2 1 4 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 0 3 4 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 2 1 7 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 2 3 4 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 0 1 4 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  apply Filter.Eventually.and
  · exact ht 5 6 4 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  exact ht 0 6 4 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])

lemma impose (p : Verts) (hm : ∀ i, nodes p i ∈ region p) (hp : proper (nodes p))
    (F : E → E → ℝ) (hf : pinned (nodes p 1) (nodes p 0) (nodes p 3) (nodes p 2) (nodes p 3) F)
    (hv : Valid (region p) 3 F) (hb : boundary F (p 0) (p 1) (p 2) (p 3) (p 4) ≤ 0) :
    system (nodes p) (vector p F) := by
  obtain ⟨rev,basezero,g0,g1⟩ := hf
  obtain ⟨d016,d263,d531,d036,d213,d561,d013,d261,d536,d236,d231,d563,d061,d237,d514,d017,d534,d037,d214,d034,d217,d234,d014,d564,d064⟩ := hp
  have e01 : F (nodes p 0) (nodes p 1) = 0 := by rw [rev,basezero,neg_zero]
  have e16 : F (nodes p 1) (nodes p 6) = 0 := basezero _
  have e60 : F (nodes p 6) (nodes p 0) = (-vector p F 0) := rev _ _
  have e26 : F (nodes p 2) (nodes p 6) = vector p F 4 := rfl
  have e63 : F (nodes p 6) (nodes p 3) = (-vector p F 8) := rev _ _
  have e32 : F (nodes p 3) (nodes p 2) = 0 := by rw [rev,g1,neg_zero]
  have e53 : F (nodes p 5) (nodes p 3) = (-vector p F 7) := rev _ _
  have e31 : F (nodes p 3) (nodes p 1) = 0 := by rw [rev,basezero,neg_zero]
  have e15 : F (nodes p 1) (nodes p 5) = 0 := basezero _
  have e03 : F (nodes p 0) (nodes p 3) = 0 := g0
  have e36 : F (nodes p 3) (nodes p 6) = vector p F 8 := rfl
  have e21 : F (nodes p 2) (nodes p 1) = 0 := by rw [rev,basezero,neg_zero]
  have e13 : F (nodes p 1) (nodes p 3) = 0 := basezero _
  have e56 : F (nodes p 5) (nodes p 6) = vector p F 12 := rfl
  have e61 : F (nodes p 6) (nodes p 1) = 0 := by rw [rev,basezero,neg_zero]
  have e30 : F (nodes p 3) (nodes p 0) = 0 := by rw [rev,g0,neg_zero]
  have e12 : F (nodes p 1) (nodes p 2) = 0 := basezero _
  have e65 : F (nodes p 6) (nodes p 5) = (-vector p F 12) := rev _ _
  have e23 : F (nodes p 2) (nodes p 3) = 0 := g1
  have e62 : F (nodes p 6) (nodes p 2) = (-vector p F 4) := rev _ _
  have e35 : F (nodes p 3) (nodes p 5) = vector p F 7 := rfl
  have e06 : F (nodes p 0) (nodes p 6) = vector p F 0 := rfl
  have e10 : F (nodes p 1) (nodes p 0) = 0 := basezero _
  have e37 : F (nodes p 3) (nodes p 7) = vector p F 9 := rfl
  have e72 : F (nodes p 7) (nodes p 2) = (-vector p F 5) := rev _ _
  have e51 : F (nodes p 5) (nodes p 1) = 0 := by rw [rev,basezero,neg_zero]
  have e14 : F (nodes p 1) (nodes p 4) = 0 := basezero _
  have e45 : F (nodes p 4) (nodes p 5) = vector p F 10 := rfl
  have e17 : F (nodes p 1) (nodes p 7) = 0 := basezero _
  have e70 : F (nodes p 7) (nodes p 0) = (-vector p F 1) := rev _ _
  have e34 : F (nodes p 3) (nodes p 4) = vector p F 6 := rfl
  have e42 : F (nodes p 4) (nodes p 2) = (-vector p F 3) := rev _ _
  have e40 : F (nodes p 4) (nodes p 0) = (-vector p F 2) := rev _ _
  have e64 : F (nodes p 6) (nodes p 4) = (-vector p F 11) := rev _ _
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h := hv _ _ _ (col025 p hm) (col163 p hm) (col631 p hm) (by
      intro i
      fin_cases i
      · exact d016
      · exact d263
      · exact d531)
    rw [cost,Fin.sum_univ_three] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 1) (nodes p 6) +
      ratio F (nodes p 2) (nodes p 6) (nodes p 3) +
      ratio F (nodes p 5) (nodes p 3) (nodes p 1) at h
    unfold ratio at h
    rw [e01,e16,e60,e26,e63,e32,e53,e31,e15] at h
    exact h
  · have h := hv _ _ _ (col025 p hm) (col316 p hm) (col631 p hm) (by
      intro i
      fin_cases i
      · exact d036
      · exact d213
      · exact d561)
    rw [cost,Fin.sum_univ_three] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 3) (nodes p 6) +
      ratio F (nodes p 2) (nodes p 1) (nodes p 3) +
      ratio F (nodes p 5) (nodes p 6) (nodes p 1) at h
    unfold ratio at h
    rw [e03,e36,e60,e21,e13,e32,e56,e61,e15] at h
    exact h
  · have h := hv _ _ _ (col025 p hm) (col163 p hm) (col316 p hm) (by
      intro i
      fin_cases i
      · exact d013
      · exact d261
      · exact d536)
    rw [cost,Fin.sum_univ_three] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 1) (nodes p 3) +
      ratio F (nodes p 2) (nodes p 6) (nodes p 1) +
      ratio F (nodes p 5) (nodes p 3) (nodes p 6) at h
    unfold ratio at h
    rw [e01,e13,e30,e26,e61,e12,e53,e36,e65] at h
    exact h
  · have h := hv _ _ _ (col025 p hm) (col136 p hm) (col361 p hm) (by
      intro i
      fin_cases i
      · exact d013
      · exact d236
      · exact d561)
    rw [cost,Fin.sum_univ_three] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 1) (nodes p 3) +
      ratio F (nodes p 2) (nodes p 3) (nodes p 6) +
      ratio F (nodes p 5) (nodes p 6) (nodes p 1) at h
    unfold ratio at h
    rw [e01,e13,e30,e23,e36,e62,e56,e61,e15] at h
    exact h
  · have h := hv _ _ _ (col025 p hm) (col136 p hm) (col613 p hm) (by
      intro i
      fin_cases i
      · exact d016
      · exact d231
      · exact d563)
    rw [cost,Fin.sum_univ_three] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 1) (nodes p 6) +
      ratio F (nodes p 2) (nodes p 3) (nodes p 1) +
      ratio F (nodes p 5) (nodes p 6) (nodes p 3) at h
    unfold ratio at h
    rw [e01,e16,e60,e23,e31,e12,e56,e63,e35] at h
    exact h
  · have h := hv _ _ _ (col025 p hm) (col631 p hm) (col174 p hm) (by
      intro i
      fin_cases i
      · exact d061
      · exact d237
      · exact d514)
    rw [cost,Fin.sum_univ_three] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 6) (nodes p 1) +
      ratio F (nodes p 2) (nodes p 3) (nodes p 7) +
      ratio F (nodes p 5) (nodes p 1) (nodes p 4) at h
    unfold ratio at h
    rw [e06,e61,e10,e23,e37,e72,e51,e14,e45] at h
    exact h
  · have h := hv _ _ _ (col025 p hm) (col163 p hm) (col714 p hm) (by
      intro i
      fin_cases i
      · exact d017
      · exact d261
      · exact d534)
    rw [cost,Fin.sum_univ_three] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 1) (nodes p 7) +
      ratio F (nodes p 2) (nodes p 6) (nodes p 1) +
      ratio F (nodes p 5) (nodes p 3) (nodes p 4) at h
    unfold ratio at h
    rw [e01,e17,e70,e26,e61,e12,e53,e34,e45] at h
    exact h
  · have h := hv _ _ _ (col025 p hm) (col316 p hm) (col741 p hm) (by
      intro i
      fin_cases i
      · exact d037
      · exact d214
      · exact d561)
    rw [cost,Fin.sum_univ_three] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 3) (nodes p 7) +
      ratio F (nodes p 2) (nodes p 1) (nodes p 4) +
      ratio F (nodes p 5) (nodes p 6) (nodes p 1) at h
    unfold ratio at h
    rw [e03,e37,e70,e21,e14,e42,e56,e61,e15] at h
    exact h
  · have h := hv _ _ _ (col025 p hm) (col316 p hm) (col471 p hm) (by
      intro i
      fin_cases i
      · exact d034
      · exact d217
      · exact d561)
    rw [cost,Fin.sum_univ_three] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 3) (nodes p 4) +
      ratio F (nodes p 2) (nodes p 1) (nodes p 7) +
      ratio F (nodes p 5) (nodes p 6) (nodes p 1) at h
    unfold ratio at h
    rw [e03,e34,e40,e21,e17,e72,e56,e61,e15] at h
    exact h
  · have h := hv _ _ _ (col025 p hm) (col136 p hm) (col741 p hm) (by
      intro i
      fin_cases i
      · exact d017
      · exact d234
      · exact d561)
    rw [cost,Fin.sum_univ_three] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 1) (nodes p 7) +
      ratio F (nodes p 2) (nodes p 3) (nodes p 4) +
      ratio F (nodes p 5) (nodes p 6) (nodes p 1) at h
    unfold ratio at h
    rw [e01,e17,e70,e23,e34,e42,e56,e61,e15] at h
    exact h
  · have h := hv _ _ _ (col025 p hm) (col136 p hm) (col471 p hm) (by
      intro i
      fin_cases i
      · exact d014
      · exact d237
      · exact d561)
    rw [cost,Fin.sum_univ_three] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 1) (nodes p 4) +
      ratio F (nodes p 2) (nodes p 3) (nodes p 7) +
      ratio F (nodes p 5) (nodes p 6) (nodes p 1) at h
    unfold ratio at h
    rw [e01,e14,e40,e23,e37,e72,e56,e61,e15] at h
    exact h
  · have h := hv _ _ _ (col025 p hm) (col136 p hm) (col714 p hm) (by
      intro i
      fin_cases i
      · exact d017
      · exact d231
      · exact d564)
    rw [cost,Fin.sum_univ_three] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 1) (nodes p 7) +
      ratio F (nodes p 2) (nodes p 3) (nodes p 1) +
      ratio F (nodes p 5) (nodes p 6) (nodes p 4) at h
    unfold ratio at h
    rw [e01,e17,e70,e23,e31,e12,e56,e64,e45] at h
    exact h
  · have h := hv _ _ _ (col025 p hm) (col613 p hm) (col471 p hm) (by
      intro i
      fin_cases i
      · exact d064
      · exact d217
      · exact d531)
    rw [cost,Fin.sum_univ_three] at h
    change 0 ≤ ratio F (nodes p 0) (nodes p 6) (nodes p 4) +
      ratio F (nodes p 2) (nodes p 1) (nodes p 7) +
      ratio F (nodes p 5) (nodes p 3) (nodes p 1) at h
    unfold ratio at h
    rw [e06,e64,e40,e21,e17,e72,e53,e31,e15] at h
    exact h
  · change boundary F (nodes p 0) (nodes p 1) (nodes p 2) (nodes p 3) (nodes p 4) ≤ 0 at hb
    rw [boundary,e01,e12,e23,e34,e40] at hb
    exact neg_nonneg.mpr hb

lemma local_result : ∀ᶠ p in 𝓝 point, Mix (region p) 3 := by
  have hc := center_cont
  have hd := continuous
  unfold ContinuousAt at hd
  rw [base] at hd
  have h0 (i j l : Fin 8) (hv : det (sample i) (sample j) (sample l) ≠ 0) :=
    det_away point (node_cont i) (node_cont j) (node_cont l) (by rwa [base])
  have hx0 := h0 1 0 3 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  have hx1 := h0 1 2 3 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x, PiLp.smul_apply])
  have ht : ∀ᶠ p in 𝓝 point, det (centroid (region p))
      (pivot (centroid (region p)) (nodes p 1) (nodes p 0) (nodes p 3))
      (pivot (centroid (region p)) (nodes p 1) (nodes p 2) (nodes p 3)) ≠ 0 := by
    refine det_away point hc (u:=fun p => centroid (region p))
      (v:=fun p => (pivot (centroid (region p)) (nodes p 1) (nodes p 0) (nodes p 3))) (w:=fun p => (pivot (centroid (region p)) (nodes p 1) (nodes p 2) (nodes p 3))) ?_ ?_ ?_
    · exact ((((node_cont 1).add (node_cont 0)).add (node_cont 3)).sub hc).sub hc
    · exact ((((node_cont 1).add (node_cont 2)).add (node_cont 3)).sub hc).sub hc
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
  have b04 : F (nodes p 0) (nodes p 4) = 0 := congrFun hz 2
  have b34 : F (nodes p 3) (nodes p 4) = 0 := congrFun hz 6
  unfold boundary at hneg
  have t0 : F (nodes p 0) (nodes p 1) = 0 := by rw [rev,basezero,neg_zero]
  have t1 : F (nodes p 1) (nodes p 2) = 0 := basezero _
  have t2 : F (nodes p 2) (nodes p 3) = 0 := g1
  have t3 : F (nodes p 3) (nodes p 4) = 0 := b34
  have t4 : F (nodes p 4) (nodes p 0) = 0 := by rw [rev,b04,neg_zero]
  linarith only [hneg,t0,t1,t2,t3,t4]

end PentMix.Table.Local.P3

